import TcpLayer.Lemmas.Frame.FirstValues
import RfcFormTcpCalls.PathAndReceive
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Reopen.EvEndsOfMemOwn
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Host.ActiveRowIncOld
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Proc.Waited
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Late.Arrival
import TcpLayer.Lemmas.Late.Window.Arrival
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.SendsCovered
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left current_append_right incAt_append_left)
open TcpLayerTopRecoverable (subLog_length_last subLog_getElem_of_conn subLog_take_length_lt_of_conn
  handoffIsnFloor_append_cases handoffRead_eq_of_current_key)
open TcpLayerTopCloseReopen (phase_start_of_peerSyn_none_ourSyns_nil peerSyn_none_of_phase_start
  mem_entries_of_entry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralProcHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ok_inj)

variable {M Bf Rn Rw Ow : Type}

/-- `arrive_process_step_rel` with the witness facts of the grown log at `cs'`. The clauses are of the row `row'`
that the handling left; the slot holds it once what waits there has started to wait. -/
theorem arrive_process_step_rel_with
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) x.t e)
    (hno_rep : urg = none → ∀ e ∈ rest, ∀ r, e ≠ .queueReport (slotRecordId at_ row) x.t r)
    (hurgent_events : ∀ n, urg = some n →
      (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
        [.queueReport (slotRecordId at_ row) x.t (.urgent n)])
    -- The record's logs after the events:
    (hcs'_nm : cs' (slotRecordId at_ row) = init ++ [inc'])
    (hcs'_other : ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n)
    (hR' : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)) cs' (tcpCookieTags cookieKey))
    (hcarried' : inc'.carried = inc.carried)
    (hsyns' : TcpProtoSpec.crossingSyns inc'.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty)
    (hack' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      AckDeadlinesOkCalls (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
          (slotRecordId at_ row) inc'.agreed inc'.proto ∧
        ∀ idx r, inc'.proto[idx]? = some (.received r) →
          needsAck inc'.agreed (inc'.proto.take idx) r = true →
          r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
          (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
            tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
          AckDeferredBelow (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
            (slotRecordId at_ row) r)
    -- Host-state update on `s'`:
    (hs'_clk : s'.clock.val = max (callTime now) s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = (s.reports_owed || row.reports.pending || row'.reports.pending))
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ =
      ok (some (TcpEffect.waitedRow row')))
    -- The row after the arrival:
    (hgen : row'.generation = row.generation)
    (hends : row'.ends = row.ends)
    (hst'_cl : row'.state ≠ .Closed)
    (hst'_lis : row'.state ≠ .Listen)
    (hnow' : row'.now.val = s'.clock.val)
    (hdef' : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hrep_row : urg = none → row'.reports.pending = row.reports.pending ∧
      rowPendingReports row' = rowPendingReports row)
    (hurgent_row : ∀ n, urg = some n → TcpLayerTopDataGeneralGo.UrgentSet row.reports row'.reports n)
    (hadv_row : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed)
    (step : TcpEffect.TimerStep row' { row with now := row'.now })
    (closing : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 → TwLive s.deferred_at row')
    (burst : ∃ es, entries inc'.log = entries inc.log ++ .received x m :: es ∧
      ∀ e ∈ es, TcpLayerTopDataGeneralGoAckObs.ReactEntry e)
    (hok : ProcRowOk mem laws config key cookieKey deviceMtu s'
      (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc')
    (pawsKept : inc'.agreed.pawsEnabled = true)
    (agreedKept : (TcpProtoSpec.peerSyn inc.proto).isSome = true →
      TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto)
    (takesFirst : TcpProtoSpec.peerSyn inc.proto = none → TakesFirst inc'.agreed inc'.proto)
    (handoffIssued : row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none)
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_am : s'.cookie_ack_mtu = s.cookie_ack_mtu := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) (h ++ [.below b]) ∧
    r.At t es ∧
    OnTime r l es t t ∧
    RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) ∧ NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧
      DueInv deviceMtu mem laws s' cs' (l ++ es) := by
  intro r t es
  replace hok := hok.waited hst'_cl
  replace hs'_rep : _ = (_ || (TcpEffect.waitedRow row').reports.pending) := hs'_rep
  replace hgen : (TcpEffect.waitedRow row').generation = _ := hgen
  replace hends : (TcpEffect.waitedRow row').ends = _ := hends
  replace hst'_cl : (TcpEffect.waitedRow row').state ≠ _ := hst'_cl
  replace hst'_lis : (TcpEffect.waitedRow row').state ≠ _ := hst'_lis
  replace hnow' : (TcpEffect.waitedRow row').now.val = _ := hnow'
  replace hdef' : ((TcpEffect.waitedRow row').cold_mask.val &&& _) = _ := hdef'
  replace hrep_row : _ → (TcpEffect.waitedRow row').reports.pending = _ ∧
    rowPendingReports (TcpEffect.waitedRow row') = _ := hrep_row
  replace hurgent_row : ∀ n, _ → TcpLayerTopDataGeneralGo.UrgentSet _ (TcpEffect.waitedRow row').reports n :=
    hurgent_row
  replace hadv_row : (TcpEffect.waitedRow row').retrans.negative_advice_owed = _ := hadv_row
  replace step : TcpEffect.TimerStep (TcpEffect.waitedRow row') { row with now := (TcpEffect.waitedRow row').now } :=
    TcpEffect.TimerView.Kept.step (TcpEffect.waitedRow_timer row') step
  have started := Started.of_waited row'
  replace closing : ((TcpEffect.waitedRow row').cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TwLive s.deferred_at (TcpEffect.waitedRow row') :=
    fun deferred => (closing deferred).frame rfl (TimersWaited.of_waited row').time_wait rfl
  generalize TcpEffect.waitedRow row' = row' at *
  set nm := slotRecordId at_ row with hnm_def
  have hne_cl : row.state ≠ .Closed := by
    intro hc; rw [hc] at hft; exact hft
  have hnot_lis : row.state ≠ .Listen := by
    intro hc; rw [hc] at hft; exact hft
  have hclk := hrel.clock_inv
  have hq_inv := hrel.host_queue
  have ht_val : t = max (callTime now) s.clock.val := by
    show (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = max (callTime now) s.clock.val
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l = s.clock.val := hclk.clock_eq.symm
    change max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = max (callTime now) s.clock.val
    rw [hlat]
  have hxt' : x.t = t := hxt
  have hle_l : r.latest l ≤ t := latest_le_clock l now
  have hnow_le_t : s.clock.val ≤ t := by rw [ht_val]; omega
  have hs'_clk_t : s'.clock.val = t := by rw [hs'_clk, ht_val]
  -- Slots of `s'` against slots of `s`.
  have hslot_at' : SlotSome mem s' at_ row' := by
    obtain ⟨n, hn, hlt, _⟩ := hslot; exact ⟨n, by rw [hs'_cnt]; exact hn, hlt, hs'_at⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 →
      (i = at_ ∧ r0 = row') ∨ (i ≠ at_ ∧ SlotSome mem s i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; rw [hs'_at] at hr; exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · rw [hs'_other i hi] at hr; exact Or.inr ⟨hi, n, by rw [← hs'_cnt]; exact hn, hlt, hr⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 →
      (i = at_ ∧ r0 = row) ∨ (i ≠ at_ ∧ SlotSome mem s' i r0) := by
    intro i r0 ⟨n, hn, hlt, hr⟩
    by_cases hi : i = at_
    · subst hi; obtain ⟨_, _, _, hr0⟩ := hslot; rw [hr0] at hr
      exact Or.inl ⟨rfl, (Option.some.inj (ok_inj hr)).symm⟩
    · exact Or.inr ⟨hi, n, by rw [hs'_cnt]; exact hn, hlt, by rw [hs'_other i hi]; exact hr⟩
  have hrec_id' : slotRecordId at_ row' = nm := by
    simp only [nm, slotRecordId, hgen]
  have hother_id_ne : ∀ i (r0 : conn.Conn Bf Rn), i ≠ at_ → slotRecordId i r0 ≠ nm := by
    intro i r0 hi heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) =
        { row := at_, generation := row.generation } := tcpNameId_inj heq
    exact hi (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  -- The burst's host events.
  have hquiet : ∀ h0 ∈ toHostLog es, QuietOf nm x.t h0 := quietOf_burst hrest
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ es)) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
    constructor
    · rintro (hn | hn)
      · exact hn
      · rw [names_of_quiet hquiet n hn]; exact hmatch0.in_names
    · exact Or.inl
  have hsub_old : ∀ z ∈ l, z ∈ l ++ es := fun _ hz => List.mem_append_left _ hz
  -- 1. `At` and the clock.
  have hat' : r.At t es := by
    intro e0 he0 te hte
    have h0 := time_burst (p := inc.pair) (m := m) hrest e0 he0
    simp only [r, tcpHostForm, HostCalls.form] at hte
    rw [h0, Option.some.injEq] at hte
    rw [← hte, hxt']
  have hnd' : NonDecreasing (l ++ es) := nonDecreasing_append_at hclk.non_decreasing hle_l hat'
  have hlat_gen : ∀ (es' L : List (CallsEv Msg)), r.latest L ≤ t →
      (∀ e ∈ es', e.time = some t) → es' ≠ [] → r.latest (L ++ es') = t := by
    intro es'
    induction es' with
    | nil => intro L _ _ hne; exact absurd rfl hne
    | cons e es' ih =>
      intro L hle hall _
      have h1 : r.latest (L ++ [e]) = t := latest_snoc_at hle (hall e List.mem_cons_self)
      rw [show L ++ e :: es' = (L ++ [e]) ++ es' by simp]
      cases es' with
      | nil => simpa using h1
      | cons e2 es2 =>
        exact ih (L ++ [e]) (le_of_eq h1) (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))
          (List.cons_ne_nil _ _)
  have hlat' : r.latest (l ++ es) = t :=
    hlat_gen es l hle_l (fun e he => by
      rw [← hxt']; exact time_burst (p := inc.pair) (m := m) hrest e he) (List.cons_ne_nil _ _)
  have hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es) := by
    refine hclk.frame [.log, .clock, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hs'_clk]; omega
      case resets => exact fun before => before.append (.of_times (time_burst hrest) (time_of_quiet hquiet))
    · clock_rest
      case clock_lt_far => rw [hs'_clk_t, ht_val]; exact hclk.call_max_lt_far now
      case non_decreasing => exact hnd'
      case clock_eq => rw [hs'_clk_t, hlat']
      case host_time_le =>
        intro e0 he0 ta hta
        rw [toHostLog_append, List.mem_append] at he0
        rcases he0 with he0 | he0
        · exact Nat.le_trans (hclk.host_time_le e0 he0 ta hta) (by rw [hs'_clk]; omega)
        · rw [time_of_quiet hquiet e0 he0 ta hta, hxt', hs'_clk_t]
      case row_now_le =>
        intro i r0 hs0
        rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hnow'.le
        · exact Nat.le_trans (hclk.row_now_le i r0 hs) (by rw [hs'_clk]; omega)
      case row_ecn_hold_clock =>
        intro i r0 hs0
        rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hok.ecn_hold_clock
        · exact (hclk.row_ecn_hold_clock i r0 hs).clock_mono (by rw [hs'_clk]; omega)
      case row_fresh_isn =>
        intro i r0 hs0
        rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
        · subst i; subst r0; exact hok.fresh_isn
        · exact (hclk.row_fresh_isn i r0 hs).clock_mono (by rw [hs'_clk]; omega)
  -- 2. `HostQueueInv`.
  have hst'_ft : HasFourTuple row'.state := by
    cases hs : row'.state <;> simp_all [HasFourTuple]
  have hrow_live : row.reset = conn.Reset.None := hRows.live_no_reset at_ row hslot hne_cl
  have hrow'_live : row'.reset = conn.Reset.None := hok.live_no_reset hst'_cl
  have hwf' := hok.slot_wf.connected hst'_ft
  have hq' : HostQueueInv mem laws s' (l ++ es) := by
    obtain ⟨ost, host, hlen_ost, hrep_ost, hnodup_ab, hab_fwd, hab_bwd⟩ := hq_inv.owed_match
    obtain ⟨prs, hprs, hnodup_prs, hpend_iff, hprs_iff⟩ := hq_inv.pending_reports_match
    have howed_l' : owedState (l ++ es) = owedState l := owedState_append_burst hrest l
    refine ⟨⟨ost, by rw [howed_l']; exact host, by rw [hs'_len]; exact hlen_ost,
        fun k hk => by rw [hs'_owed, hs'_start]; exact hrep_ost k (by rw [← hs'_len]; exact hk),
        hnodup_ab, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm0 entry hmem
      obtain ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi, hrid, hrst, hom⟩ := hab_fwd nm0 entry hmem
      rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
      · subst i; subst r0; rw [hrow_live] at hrst; cases hrst
      · exact ⟨i, r0, ends0, seq0, tos0, hop0, p0, v0, e0, hsi', hrid, hrst, hom⟩
    · intro i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi hrst
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0; rw [hrow'_live] at hrst; cases hrst
      · exact hab_bwd i r0 ends0 seq0 tos0 hop0 p0 v0 e0 hsi0 hrst
    · rintro ⟨i, r0, hsi, hne0, hdef0⟩
      rw [hs'_dm]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hq_inv.deferred_rows_sync ⟨at_, row, hslot, hne_cl, by rw [← hdef']; exact hdef0⟩
      · exact hq_inv.deferred_rows_sync ⟨i, r0, hsi0, hne0, hdef0⟩
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hrec_id']
        exact List.mem_append_left _ (hq_inv.deferred_row_logged at_ row hslot hne_cl
          (by rw [← hdef']; exact hdef0))
      · exact List.mem_append_left _ (hq_inv.deferred_row_logged i r0 hsi0 hne0 hdef0)
    · intro i r0 hsi hne0 hdef0
      rw [hs'_da]
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        have put := hdef'.symm.trans_ne hdef0
        have before := hq_inv.put_off_le hclk hslot hne_cl put
        exact (hq_inv.deferred_timers at_ row hslot hne_cl put).of_arrival step (closing hdef0)
          (hRows.slot_wf at_ row hslot).deferred_first hwf'.rto_min (by rw [hnow', hs'_clk]; omega)
          (before.trans_lt hclk.clock_lt_far) (hwf'.una_le_next.trans hwf'.next_le_max)
      · exact hq_inv.deferred_timers i r0 hsi0 hne0 hdef0
    · intro hdo; rw [hs'_len]; exact hq_inv.deferred_owed_imp (by rw [← hs'_dm]; exact hdo)
    · rw [hs'_dm]; exact hq_inv.deferred_mask_bits
    · intro hdm0; rw [hs'_da]; exact hq_inv.deferred_at_far (by rw [← hs'_dm]; exact hdm0)
    · intro hro i r0 hsi
      have hflags : s.reports_owed = false ∧ row.reports.pending = false ∧ row'.reports.pending = false := by
        simpa only [Bool.or_eq_false_iff, and_assoc] using hs'_rep.symm.trans hro
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        exact hflags.2.2
      · exact hq_inv.reports_owed_sound hflags.1 i r0 hsi0
    · intro hao i r0 hsi
      rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
      · subst i; subst r0
        rw [hadv_row]; exact hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) at_ row hslot
      · exact hq_inv.advice_owed_sound (by rw [← hs'_adv]; exact hao) i r0 hsi0
    · cases urg with
      | none =>
        obtain ⟨hrow_pending, hrow_reports⟩ := hrep_row rfl
        refine ⟨prs, pendingReports_append_burst hrest (hno_rep rfl) hprs, hnodup_prs,
          fun i r0 hsi => ?_, fun nm0 rp => ?_⟩
        · rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
          · subst i; subst r0
            rw [hrow_pending, hrow_reports]; exact hpend_iff at_ row hslot
          · exact hpend_iff i r0 hsi0
        · rw [hprs_iff nm0 rp]
          constructor
          · rintro ⟨i, r0, hsi, hrid, hrp⟩
            rcases hslot_fwd i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi'⟩
            · subst i; subst r0
              exact ⟨at_, row', hslot_at', hrec_id'.trans hrid, by rwa [hrow_reports]⟩
            · exact ⟨i, r0, hsi', hrid, hrp⟩
          · rintro ⟨i, r0, hsi, hrid, hrp⟩
            rcases hslot_rel i r0 hsi with ⟨hi_eq, hr_eq⟩ | ⟨_, hsi0⟩
            · subst i; subst r0
              exact ⟨at_, row, hslot, hrec_id'.symm.trans hrid, by rwa [hrow_reports] at hrp⟩
            · exact ⟨i, r0, hsi0, hrid, hrp⟩
      | some n =>
        have urgent := hurgent_row n rfl
        have hrow_reports := row_pending_urgent_membership urgent.close_kept urgent.icmp_kept
          urgent.r1_kept urgent.abandoned_kept urgent.urgent urgent.remaining
        obtain ⟨hnd, hmem⟩ := matched_reports_after_urgent hslot hslot_at' rfl hrec_id'
          hother_id_ne hslot_fwd hslot_rel hnodup_prs hprs_iff hrow_reports
        refine ⟨upsertReport prs nm (.urgent n), ?_, hnd, fun i r0 hsi => ?_, hmem⟩
        · rw [pendingReports_append_burst_reports hrest hprs]
          exact congrArg (pendingReportsFrom prs) (hurgent_events n rfl)
        · rcases hslot_rel i r0 hsi with ⟨rfl, rfl⟩ | ⟨_, hsi0⟩
          · rw [urgent.pending]
            refine ⟨fun _ hnil => ?_, fun _ => rfl⟩
            have hh := (hrow_reports (.urgent n)).mpr (Or.inl rfl)
            rw [hnil] at hh
            cases hh
          · exact hpend_iff i r0 hsi0
  -- 3. `RowMatchesInc` of the processed row and of every other row.
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) nm row' inc' := by
    rw [← hrec_id']
    exact (hok.slot_wf.connected hst'_ft).matched.1
  have hmatch_other : ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId i r0) r0 inc0 := by
    intro i r0 inc0 hne_i hm0
    have hne_n : slotRecordId i r0 ≠ nm := hother_id_ne i r0 hne_i
    exact { hm0 with
      in_names := (hnames_eq _).mpr hm0.in_names
      listen_sync := fun hlis => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis
        refine ⟨h1, h2, h3, ?_, h5, ?_⟩
        · rw [toHostLog_append, awaitsAt_append_quiet hquiet]; exact h4
        · rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append,
            subLog_of_quiet_ne hquiet hne_n, List.append_nil]
          exact h6
      passive_binding_sync := by rw [toHostLog_append, awaitsAt_append_quiet hquiet]; exact hm0.passive_binding_sync
      syn_recv_listen_carried := fun received passive => by
        have carried := hm0.syn_recv_listen_carried received passive
        rw [toHostLog_append, awaitsAt_append_quiet hquiet]
        exact carried }
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hmatch0.in_names
  have hgl_at : (cs' (slotRecordId at_ row')).getLast? = some inc' := by
    rw [hrec_id', hcs'_nm]; simp
  -- 4. `RowsInv`.
  have hreop_clean' : ∀ nm0 ∈ names (toHostLog (l ++ es)), ∀ inc0 ∈ cs' nm0,
      ∀ y m0, (inc0.start = .reopened ∧
        inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm0 hnm0 inc0 hinc0 y m0 hcar
    have hnm_l := (hnames_eq nm0).mp hnm0
    by_cases heq : nm0 = nm
    · subst heq
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
      rcases hinc0 with hp | rfl
      · exact hRows.reopen_no_syn_data _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp)
          y m0 hcar
      · have hstart : inc.start = .reopened := by
          have hrA := hR.1 _ hnm_l
          have hrB := hR'.1 _ hnm0
          rw [hcs_nm] at hrA
          rw [hcs'_nm] at hrB
          by_cases hinit : init = []
          · subst hinit
            obtain ⟨c, r0, hc, hcs, -⟩ := hrB.1
            simp only [List.nil_append, List.cons.injEq] at hc
            rw [← hc.1] at hcs
            rw [hcs] at hcar
            cases hcar.1
          · have ha := hrA.2.1
            have hb := hrB.2.1
            simp only [List.map_append, List.map_cons, List.map_nil] at ha hb
            exact linked_last_reopened none (init.map Inc.toConn) inc.toConn inc0.toConn ha hb
              (by simpa using hinit) hcar.1
        exact hRows.reopen_no_syn_data _ hnm_l inc hinc_mem y m0
          ⟨hstart, by rw [← hcarried']; exact hcar.2⟩
    · rw [hcs'_other nm0 heq] at hinc0
      exact hRows.reopen_no_syn_data _ hnm_l inc0 hinc0 y m0 hcar
  have currentNoListen : nextStart inc'.toConn ≠ .listen := by
    intro next
    cases last : inc'.proto.getLast? with
    | none => simp [nextStart, last] at next
    | some event =>
      cases event with
      | received received =>
        have action : received.d.action = .toListen := by
          by_contra other
          by_cases reopen : received.d.action = .reopen <;>
            simp [nextStart, last, other, reopen] at next
        obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
        have live := hmatch'.not_ended
        rw [shape] at live
        unfold ended at live
        rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.any_append] at live
        simp [action] at live
      | closed time cause =>
        obtain ⟨pre, shape⟩ := List.getLast?_eq_some_iff.mp last
        have live := hmatch'.not_ended
        rw [shape, TcpLayerTopHandshakeReclaim.ended_snoc_closed] at live
        cases live
      | _ => simp [nextStart, last] at next
  have listenClean : ∀ nm0 ∈ names (toHostLog (l ++ es)), ∀ inc0 ∈ cs' nm0,
      nextStart inc0.toConn = .listen → proj (entries (startPrefix inc0.agreed inc0.log)) = [] := by
    intro nm0 named inc0 member next
    have oldNamed := (hnames_eq nm0).mp named
    by_cases same : nm0 = nm
    · subst nm0
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at member
      rcases member with previous | rfl
      · exact hRows.listen_start_clean nm oldNamed inc0
          (by rw [hcs_nm]; exact List.mem_append_left _ previous) next
      · exact False.elim (currentNoListen next)
    · rw [hcs'_other nm0 same] at member
      exact hRows.listen_start_clean nm0 oldNamed inc0 member next
  -- An active row of the new state is the processed one or an old one.
  have hact_to_old : ∀ i r0 inc0, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) i r0 inc0 →
      (i = at_ ∧ r0 = row' ∧ inc0 = inc') ∨ (i ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc0) := by
    intro i r0 inc0 hact_i
    rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
    · subst i; subst r0; left
      have hgl := hact_i.2.2.1; rw [hgl_at] at hgl
      exact ⟨rfl, rfl, (Option.some.inj hgl).symm⟩
    · right
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
        hcs'_other _ (hother_id_ne i r0 hne_i)
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
        rw [← hcs_eq]; exact hact_i.2.2.1
      exact ⟨hne_i, hs, hact_i.2.1, hgl, activeRowInc_old hRows hs hact_i.2.1 hgl⟩
  have grownOwn : inc'.own = inc.own ++ (subLog nm (toHostLog es)).map (·.ev) := by
    have before := (hR.1 nm hmatch0.in_names).ownEvents
    have after := (hR'.1 nm hmatch'.in_names).ownEvents
    rw [hcs_nm] at before
    rw [hcs'_nm, show l ++ procEv nm inc.pair x m :: rest = l ++ es from rfl, toHostLog_append,
      TcpLayerTopRecoverable.subLog_append, List.map_append, before] at after
    simp only [List.map_append, List.flatten_append, List.append_assoc, List.append_cancel_left_eq,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at after
    exact after.symm
  have received : .entry (.received x m) ∈ inc'.own := by
    rw [grownOwn]
    exact List.mem_append_right _ (by simp [es, procEv, toHostLog, subLog, ← hnm_def])
  have receiveLogged : OnlyLogged (toHostLog [procEv nm inc.pair x m]) :=
    OnlyLogged.arrival (OnlyLogged.stays_of_live hmatch'.not_ended received)
  have stepLogged : OnlyLogged (toHostLog es) :=
    receiveLogged.appendCalls (internalConnEvs_only_logged hrest)
  have ordinary : ∀ n tag time, HostEv.conn n tag ∈ toHostLog es →
      tag.ev ≠ .entry (.wire (.closed time .handOff)) := by
    intro n tag time member closes
    rw [show es = [procEv nm inc.pair x m] ++ rest from rfl, toHostLog_append] at member
    rcases List.mem_append.mp member with receive | internal
    · simp only [procEv, toHostLog, List.mem_singleton, HostEv.conn.injEq] at receive
      rw [receive.2] at closes
      cases closes
    · exact internalConnEvs_no_handoff hrest n tag time internal closes
  have sendsNothing : ((toHostLog es).flatMap hostEvents).any plainSend = false := by
    rw [show es = [procEv nm inc.pair x m] ++ rest from rfl, toHostLog_append, List.flatMap_append,
      List.any_append, internalConnEvs_quiet hrest]
    rfl
  have complete := TcpLayerTopFrameToListen.handOffsComplete_append_safe
    hRows.handOffs_complete ordinary
  have grown := hR'.1 nm ((hnames_eq nm).mpr hmatch0.in_names)
  have ownAppend : inc'.own = inc.own ++ (subLog nm (toHostLog es)).map Tagged.ev := by
    have reading := grown.ownEvents
    rw [toHostLog_append, TcpLayerTopRecoverable.subLog_append, List.map_append, hrec_nm.ownEvents,
      hcs_nm, hcs'_nm] at reading
    simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] at reading
    exact List.append_cancel_left reading.symm
  have protoAppend : inc'.proto = inc.proto ++ proj (entries ((subLog nm (toHostLog es)).map Tagged.ev)) := by
    change proj (entries (inc'.carried ++ inc'.own)) = _
    rw [hcarried', ownAppend, ← List.append_assoc, Uniq.entries_append, Uniq.proj_append]
    rfl
  have previousLength : (subLog nm (toHostLog l)).length = totalOwn init + inc.own.length :=
    subLog_length_last hR hmatch0.in_names hcs_nm
  have samePair : inc'.pair = inc.pair := by
    rw [← hmatch'.pair_eq hst'_ft, ← hmatch0.pair_eq hft, hends]
  have startOnly (a a' : Agreed) (p : List Event) : (phase a p == .start) = (phase a' p == .start) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro start
      obtain ⟨peer, ours⟩ := peerSyn_none_of_phase_start start
      exact phase_start_of_peerSyn_none_ourSyns_nil _ _ peer ours
    · intro start
      obtain ⟨peer, ours⟩ := peerSyn_none_of_phase_start start
      exact phase_start_of_peerSyn_none_ourSyns_nil _ _ peer ours
  have recordsBefore (i n : Nat) :
      recordAt cs' ((toHostLog l).take i) n = recordAt cs ((toHostLog l).take i) n := by
    rw [recordAt_eq, recordAt_eq]
    by_cases selected : n = nm
    · subst n
      rw [hcs'_nm, hcs_nm]
      generalize indexEq : (subLog nm ((toHostLog l).take i)).length = k
      have limit : k ≤ totalOwn init + inc.own.length := by
        rw [← indexEq, ← previousLength]
        exact TcpLayerTopHandshakeHostLog.subLog_length_take_le _ _ _
      by_cases earlier : k < totalOwn init
      · apply TcpLayerTopRecoverable.stateOf_congr
        rw [current_append_left init [inc'] earlier, current_append_left init [inc] earlier]
      · let evs := inc.carried ++ inc.own.take (k - totalOwn init)
        have before : current (init ++ [inc]) k = some (inc, evs) := by
          rw [current_append_right init [inc] (by simp) (by omega)]
          rfl
        have after : current (init ++ [inc']) k = some (inc', evs) := by
          rw [current_append_right init [inc'] (by simp) (by omega)]
          have taken : inc'.own.take (k - totalOwn init) = inc.own.take (k - totalOwn init) := by
            rw [ownAppend, List.take_append_of_le_length (by omega)]
          simp only [current, taken, hcarried', evs]
        exact TcpLayerTopRecoverable.stateOf_of_same_current _ after before samePair (startOnly _ _ _)
    · rw [hcs'_other n selected]
  have donorFrame i n tag time (atTag : (toHostLog l)[i]? = some (.conn n tag))
      (closes : tag.ev = .entry (.wire (.closed time .handOff))) :
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
        (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases selected : n = nm
    · subst n
      generalize count : (subLog nm ((toHostLog l).take i)).length = k
      have closeRead := subLog_getElem_of_conn atTag
      rw [count] at closeRead
      have ownRead : ((subLog nm (toHostLog l)).map Tagged.ev)[k]? = some tag.ev := by
        rw [List.getElem?_map, closeRead]
        rfl
      rw [hrec_nm.ownEvents, hcs_nm, List.map_append, List.flatten_append,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at ownRead
      have earlier : k < totalOwn init := by
        by_contra outside
        rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at ownRead
        have wireEntry : Entry.wire (.closed time .handOff) ∈ entries inc.log := by
          apply mem_entries_of_entry
          exact List.mem_append_right _ (closes ▸ List.mem_of_getElem? ownRead)
        have wireEvent : Event.closed time .handOff ∈ inc.proto :=
          List.mem_filterMap.mpr ⟨_, wireEntry, rfl⟩
        obtain ⟨before, after, events⟩ := List.append_of_mem wireEvent
        have ended : TcpProtoSpec.ended inc.proto = true := by
          rw [events, show before ++ Event.closed time .handOff :: after =
            (before ++ [.closed time .handOff]) ++ after by simp]
          exact TcpLayerTopTimersTickReads.ended_append_of_ended _
            (TcpLayerTopHandshakeReclaim.ended_snoc_closed before time .handOff) after
        exact Bool.false_ne_true (hmatch0.not_ended.symm.trans ended)
      rw [hcs'_nm, hcs_nm, current_append_left init [inc'] earlier, current_append_left init [inc] earlier]
    · rw [hcs'_other n selected]
  have handoffRecipient : ∀ i r0 c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) i r0 c →
      r0.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ es)) cs' (slotRecordId i r0) c = true := by
    intro i r0 c active fromTw
    rcases hact_to_old i r0 c active with ⟨rfl, rfl, rfl⟩ | ⟨other, old⟩
    · rw [hok.from_tw_clear] at fromTw
      cases fromTw
    · have records := hcs'_other _ (hother_id_ne i r0 other)
      have last := old.2.2.1
      rw [toHostLog_append, hostHandedOff_append_same records
        (fun j donor close time _ atTag closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hRows.handOffs_complete ordinary j donor close
            time atTag closes)
        (fun j n tag time _ atTag closes => handoffRead_eq_of_current_key (donorFrame j n tag time atTag closes))
        (fun j _ n _ => congrArg (·.listening) (recordsBefore j n))
        c (records.symm ▸ List.mem_of_getLast? last)]
      exact hRows.handoff_recipient i r0 c old fromTw
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs' (l ++ es) := by
    refine handoffIsnFloor_append_cases hRows.handoff_isn_floor hRows.handOffs_complete
      (toHostLog_append l es) donorFrame ?_ ?_
    · intro i r0 c active j donor close time y atTag closes paired chosen unsent
      rcases hact_to_old i r0 c active with ⟨sameSlot, sameRow, sameInc⟩ | ⟨other, old⟩
      · subst i; subst r0; subst c
        exfalso
        rw [hrec_id'] at paired chosen
        have count : (subLog nm ((toHostLog l).take (j + 1))).length < totalOwn init + inc.own.length := by
          rw [← previousLength]
          exact subLog_take_length_lt_of_conn paired
        have earlier : ¬ (subLog nm ((toHostLog l).take (j + 1))).length < totalOwn init := by
          intro early
          rw [hcs'_nm, incAt_append_left init [inc'] early] at chosen
          have linked := hrec_nm.2.1
          rw [hcs_nm] at linked
          have ended := Uniq.ended_of_mem_init_linked init inc linked inc' (incAt_mem _ _ _ chosen)
          exact Bool.false_ne_true (hmatch'.not_ended.symm.trans ended)
        have previousRead : incAt (cs nm) (subLog nm ((toHostLog l).take (j + 1))).length = some inc := by
          rw [hcs_nm, TcpLayerTopHandshakeHostLog.incAt_append_right init [inc] (Nat.le_of_not_lt earlier)]
          simp only [incAt, show (subLog nm ((toHostLog l).take (j + 1))).length - totalOwn init <
            inc.own.length by omega, ↓reduceIte]
        have previousUnsent : (sndState inc.agreed inc.proto).iss = none := by
          obtain ⟨_, _, _, trace⟩ := grown.incOk inc' (by rw [hcs'_nm]; simp)
          have syns := (SendStream.noIss_inv inc'.proto trace.events_ok unsent).syns
          rw [protoAppend, show ourSyns (inc.proto ++ proj (entries ((subLog nm (toHostLog es)).map Tagged.ev))) =
            ourSyns inc.proto ++ ourSyns (proj (entries ((subLog nm (toHostLog es)).map Tagged.ev))) by
              simp only [ourSyns, txs, List.filterMap_append, List.map_append, List.filter_append]] at syns
          exact SendStream.iss_none_of_ourSyns_nil inc.proto (List.append_eq_nil_iff.mp syns).1
        have old : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩
        obtain ⟨_, _, _, fromTw, _⟩ :=
          hRows.handoff_isn_floor j donor close time at_ row inc y old atTag closes
            (hRows.handOffs_complete j donor close time atTag closes) paired previousRead previousUnsent
        exact handoffIssued fromTw previousUnsent
      · rw [hcs'_other _ (hother_id_ne i r0 other)] at chosen
        exact ⟨i, r0, c, old, rfl, rfl, id, chosen⟩
    · intro j outside _ tag time _ _ _ _ active atTag closes
      rw [toHostLog_append, List.getElem?_append_right outside] at atTag
      exact (ordinary _ tag time (List.mem_of_getElem? atTag) closes).elim
  have hRows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) := by
    refine hRows.keep (gen := hs'_gen) (complete := (toHostLog_append l es).symm ▸ complete)
      (recipient := handoffRecipient) (floor := floor)
      (paws := hRows.paws_used.last_used (fun n => (hnames_eq n).mp) hcs_nm hcs'_nm
        (fun n ne _ => hcs'_other n ne) pawsKept)
      (sends := hRows.sends_covered.last (fun n => (hnames_eq n).mp) hcs_nm hcs'_nm
        (fun n ne _ => hcs'_other n ne) fun covers => by
          obtain ⟨_, _, events⟩ := TcpLayerTopFrameSends.events_of_reads hR'
            ((hnames_eq nm).mpr hmatch0.in_names) (inc := inc') (by rw [hcs'_nm]; simp)
          rw [protoAppend] at events ⊢
          exact TcpLayerTopFrameSends.covers_of_arrival covers events agreedKept
            (quiet_record sendsNothing nm))
      (firsts := hRows.first_values.last (fun n => (hnames_eq n).mp) hcs_nm hcs'_nm
        (fun n ne _ => hcs'_other n ne) fun first => by
          cases before : TcpProtoSpec.peerSyn inc.proto with
          | none => exact takesFirst before
          | some r =>
            obtain ⟨_, _, events⟩ := TcpLayerTopFrameSends.events_of_reads hR hmatch0.in_names (inc := inc)
              (by rw [hcs_nm]; simp)
            rw [protoAppend]
            exact TcpLayerTopFrameFirsts.of_same first events before (agreedKept (by rw [before]; rfl)))
      (fun _ hnm => (hnames_eq _).mp hnm)
      ⟨?_, ?_, hreop_clean', listenClean, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [hs'_cnt]; exact hc, hle⟩
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · refine
          { cold_mask_sound := ?_, live_no_reset := ?_, live_no_close_report := ?_, est_fin_none := ?_
            est_recv_fin := ?_, closed_fin_none := ?_, iss_lt := ?_
            rx_shift_eq := ?_, retrans_limits_wf := ?_, next_rtt_default := ?_, syn_una_iss_sync := ?_
            ts_offset_sync := ?_, receive_shift_sync := ?_, pre_sync_clean := ?_, send_max_le_buf := ?_ }
        · subst i; subst r0; exact hok.cold_mask_sound
        · intro hne0; subst i; subst r0; exact hok.live_no_reset hne0
        · intro hne0; subst i; subst r0; exact hok.live_no_close_report hne0
        · intro established; subst i; subst r0; exact hok.est_fin_none established
        · intro established; subst i; subst r0; exact hok.est_recv_fin established
        · intro closed; subst i; subst r0; exact hok.closed_fin_none closed
        · subst i; subst r0; exact hok.iss_lt
        · subst i; subst r0; exact hok.rx_shift_eq
        · subst i; subst r0; exact hok.retrans_limits_wf
        · subst i; subst r0; exact hok.next_rtt_default
        · intro hft0; subst i; subst r0; exact hok.syn_una_iss_sync hft0
        · intro hft0; subst i; subst r0; exact hok.ts_offset_sync hft0
        · intro hft0; subst i; subst r0; exact hok.receive_shift_sync hft0
        · subst i; subst r0; exact hok.pre_sync_clean
        · intro hft0; subst i; subst r0; exact hok.send_max_le_buf hft0
      · exact hRows.rows i r0 hs
    · intro nm0 hnm0 inc0 hinc0 hcr
      have hnm_l := (hnames_eq nm0).mp hnm0
      by_cases heq : nm0 = nm
      · subst heq
        rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
        rcases hinc0 with hp | rfl
        · exact hRows.all_syns_ws _ hnm_l inc0 (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · exact hsyns' hcr
      · rw [hcs'_other nm0 heq] at hinc0
        exact hRows.all_syns_ws _ hnm_l inc0 hinc0 hcr
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0
        have hwf := hok.slot_wf
        exact { hwf with
          listener := fun hl => absurd hl hst'_lis
          connected := fun hft' =>
            { hwf.connected hft' with
              matched := ⟨inc', hgl_at, (hwf.connected hft').matched.1,
                (hwf.connected hft').matched.2⟩ } }
      · have hwf := hRows.slot_wf i r0 hs
        have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
          hcs'_other _ (hother_id_ne i r0 hne_i)
        refine { hwf with listener := fun hl => ?_, connected := fun hft' => ?_ }
        · obtain ⟨hwk, inc0, hgl, hm0, hg⟩ := hwf.listener hl
          exact ⟨hwk, inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩
        · obtain ⟨inc0, hgl, hm0, hg⟩ := (hwf.connected hft').matched
          exact { hwf.connected hft' with
            matched := ⟨inc0, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc0 hne_i hm0, hg⟩ }
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', hst'_cl, hrec_id', hmatch'⟩ hno
        · rw [hcs'_other nm0 heq] at hinc0; exact hinc0
      have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        by_cases hi : i = at_
        · subst i
          obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
          rw [hr0] at hr1; have hr_eq := Option.some.inj (ok_inj hr1); subst hr_eq
          have hnm_eq : nm0 = nm := hnm_i.symm
          subst hnm_eq
          rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · have hlk := hrec_nm.2.1; rw [hcs_nm] at hlk
            have hend_t := linked_init_ended hlk inc0 hp
            rw [hm0.not_ended] at hend_t; cases hend_t
          · exact hno ⟨at_, row', hslot_at', hst'_cl, hrec_id', hmatch'⟩
        · exact hno ⟨i, r0, ((hslot_fwd i r0 hs).resolve_left (fun h0 => hi h0.1)).2,
            hne0, hnm_i, by rw [← hnm_i]; exact hmatch_other i r0 inc0 hi (hnm_i ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hinc_l hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclk' hR' hreop_clean' listenClean hnm0 hinc0 hend⟩
    · intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨hi_eq, hr1_eq⟩ | ⟨_, h1⟩
      · subst i; subst r1
        rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; exact absurd rfl hne_ij
        · rw [hends]; exact hRows.unique_tcb at_ j row r2 hne_ij hslot h2 hft hf2
      · rcases hslot_rel j r2 hs2 with ⟨hj_eq, hr2_eq⟩ | ⟨_, h2⟩
        · subst j; subst r2; rw [hends]
          exact hRows.unique_tcb i at_ r1 row hne_ij h1 hslot hf1 hft
        · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
    · intro i r0 inc0 hact_i hftw
      rcases hslot_rel i r0 hact_i.1 with ⟨hi_eq, hr_eq⟩ | ⟨hne_i, hs⟩
      · subst i; subst r0; rw [hok.from_tw_clear] at hftw; cases hftw
      · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
          hcs'_other _ (hother_id_ne i r0 hne_i)
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by
          rw [← hcs_eq]; exact hact_i.2.2.1
        have hm0 := activeRowInc_old hRows hs hact_i.2.1 hgl
        have hact0 : ActiveRowInc deviceMtu mem laws s cs l i r0 inc0 := ⟨hs, hact_i.2.1, hgl, hm0⟩
        exact hRows.reopen_saved_sync i r0 inc0 hact0 hftw
  -- 5. `NotBeforeInv`.
  have hNB' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i hne0
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.rto_floor hne0
      · exact hNB.rto_floor i r0 inc0 hact0 hne0
    · intro i r0 inc0 hact_i hne0
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.persist_floor hne0
      · exact hNB.persist_floor i r0 inc0 hact0 hne0
    · intro i r0 inc0 hact_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.persist_at_una
      · exact (hNB.persist_at_una i r0 inc0 hact0).clock_mono (by rw [hs'_clk]; omega)
    · intro i r0 inc0 hact_i htw
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.time_wait_exact htw
      · exact hNB.time_wait_exact i r0 inc0 hact0 htw
    · intro i r0 hs0 hne_tw
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.time_wait_only hne_tw
      · exact hNB.time_wait_only i r0 hs hne_tw
    · intro i r0 hs0 hut_ne
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.user_timeout_valid hut_ne
      · exact hNB.user_timeout_valid i r0 hs hut_ne
    · intro i r0 hs0 hid_ne
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.idle_positive_and_eligible hid_ne
      · exact hNB.idle_positive_and_eligible i r0 hs hid_ne
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.idle_deadlines_exact
      · exact hNB.idle_deadlines_exact i r0 hs
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.rtt_min_floor
      · exact hNB.rtt_min_floor i r0 hs
    · intro i r0 hs0
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.timers_wake_eq
      · exact hNB.timers_wake_eq i r0 hs
  -- 6. `DueInv`.
  have hDue' : DueInv deviceMtu mem laws s' cs' (l ++ es) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc0 hact_i how_ne
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.owed_conn_replies how_ne
      · exact owedHeld_mono (hDue.owed_conn_replies i r0 inc0 hact0 how_ne)
          (by rw [hs'_clk]; omega)
    · intro i r0 inc0 hact_i hss_i hnx
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.active_open_syn_due hss_i hnx
      · exact (hDue.active_open_syn_due i r0 inc0 hact0 hss_i hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by rw [hs'_clk]; omega)⟩)
    · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.ack_deadline_armed idx rx hidx hneeds hno_ack
      · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx hact0 hidx hneeds hno_ack
        refine ⟨h1, h2, h3, ?_⟩
        rcases hdisj with h1' | ⟨ha, hdef, hsub⟩ | h3'
        · exact Or.inl h1'
        · refine Or.inr (Or.inl ⟨ha, hdef, ?_⟩)
          rcases hsub with hdb | hle_c
          · exact Or.inl (ackDeferredBelow_mono hsub_old hdb)
          · exact Or.inr (Nat.le_trans hle_c (by rw [hs'_clk]; omega))
        · exact Or.inr (Or.inr h3')
    · intro i r0 inc0 t0 hact_i heo
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.unacked_rto_armed t0 heo
      · obtain ⟨hlt, hdisj⟩ := hDue.unacked_rto_armed i r0 inc0 t0 hact0 heo
        refine ⟨hlt, ?_⟩
        rcases hdisj with hrd | hrt | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hrt)
        · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hlt
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.unacked_retransmit_armed hlt
      · exact (hDue.unacked_retransmit_armed i r0 inc0 hact0 hlt).imp_right
          (fun h => h.imp_left (fun hsat => hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 b0 hact_i hpw hbuf
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.zwp_armed b0 hpw hbuf
      · obtain ⟨hz1, hz2⟩ := hDue.zwp_armed i r0 inc0 b0 hact0 hpw hbuf
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases hz1 heq with hrd | hp | hrt_zwp | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hp)
          · exact Or.inr (Or.inr (Or.inl hrt_zwp))
          · exact Or.inr (Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega))))
        · rcases hz2 hlt with hrd | hrt | hsat
          · exact Or.inl hrd
          · exact Or.inr (Or.inl hrt)
          · exact Or.inr (Or.inr (hsat.clock_mono (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        obtain ⟨_, log, reacts⟩ := burst
        have active : ActiveRowInc deviceMtu mem laws s cs l at_ row inc := ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩
        have own := hRows.slot_wf at_ row hslot
        have now := hclk.row_now_le at_ row hslot
        refine (hDue.window_waits at_ row inc active).of_arrival hmatch0 hmatch' hft hst'_ft (own.connected hft) hwf' step
          started hdef' ((hRows.syn_una_iss_sync at_ row hslot hft).1) own.deferred_first
          ((hDue.resend_kept at_ row inc active).stamps.come hft) (now.trans (by rw [hnow', hs'_clk]; omega))
          (fun over => (TcpLayerTopCloseArriveCommon.timeWait_send_clean hR' hRows' hNB' hact_i over).2.2.1) log reacts
          (by rw [hnow', hs'_clk_t, hxt']) (fun e inside => ?_) agreedKept
        have grown : entries inc'.log = entries inc.log ++ entries ((subLog nm (toHostLog es)).map (·.ev)) := by
          rw [← entries_append_hl, ← List.append_assoc, ← grownOwn, ← hcarried']
          rfl
        have inside : e ∈ entries ((subLog nm (toHostLog es)).map (·.ev)) := by
          rw [← List.append_cancel_left (log.symm.trans grown)]
          exact List.mem_cons_of_mem _ inside
        obtain ⟨_, member, at_⟩ := TcpLayerTopTimersTickEcnRfc.entry_time_mem _ e inside
        obtain ⟨tag, member, rfl⟩ := List.mem_map.mp member
        obtain ⟨_, same, -, time⟩ := hquiet _ (TcpLayerTopRecoverable.mem_subLog member)
        cases same
        exact Option.some.inj (at_.symm.trans time)
      · exact hDue.window_waits i r0 inc0 hact0
    · intro i r0 inc0 hact_i hfin
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.fin_queued_progress hfin
      · rcases hDue.fin_queued_progress i r0 inc0 hact0 hfin with hrd | hlt | hp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (Or.inl hp))
        · exact Or.inr (Or.inr (Or.inr (by rw [hs'_clk]; omega)))
    · intro i r0 inc0 hact_i hfin huna hbuf
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.fin_queued_ready hfin huna hbuf
      · exact hDue.fin_queued_ready i r0 inc0 hact0 hfin huna hbuf
    · intro i r0 inc0 hact_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.text_kept
      · exact hDue.text_kept i r0 inc0 hact0
    · intro i r0 inc0 hact_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0
        obtain ⟨react, log, reacts⟩ := burst
        have trace' := (hR'.1 nm hmatch'.in_names).2.2.2.2.2.2.2.2 inc' (by rw [hcs'_nm]; simp)
        obtain ⟨_, -, -, trace'⟩ := trace'
        have wf := (hRows.slot_wf at_ row hslot).connected hft
        have max : row'.send.max = row.send.max := step.max
        refine (hDue.resend_kept at_ row inc ⟨hslot, hne_cl, by rw [hcs_nm]; simp, hmatch0⟩).of_arrival step
          hok.resend_owed hft ((hclk.row_now_le at_ row hslot).trans (by rw [hnow', hs'_clk]; omega)) hwf'.rto_min log (fun _ member => ?_) (fun _ member => ?_) trace'.1 trace'.events_ok
          fun moved flight => ?_
        · obtain ⟨⟩ | ⟨_, again⟩ := member
          rcases reacts _ again with h | h | h | h | h <;> simp at h
        · obtain ⟨⟩ | ⟨_, again⟩ := member
          obtain ⟨_, same⟩ := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj reacts _ again
          cases same
        · rw [(hmatch0.snd_sync hft (wf.iss_le_una.trans_lt flight)).2.1]
          have room := wf.send_room.1
          exact hmatch'.acked hst'_ft (hwf'.iss_le_una.trans (hwf'.una_le_next.trans hwf'.next_le_max)) moved
            (hwf'.una_le_next.trans hwf'.next_le_max) (by rw [max]; omega)
      · exact (hDue.resend_kept i r0 inc0 hact0).mono (by rw [hs'_clk]; omega)
    · intro i r0 inc0 hact_i hft0 hnss hbuf heq
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.unsent_progress hft0 hnss hbuf heq
      · rcases hDue.unsent_progress i r0 inc0 hact0 hft0 hnss hbuf heq with hrd | hp | hsat
        · exact Or.inl hrd
        · exact Or.inr (Or.inl hp)
        · exact Or.inr (Or.inr (by rw [hs'_clk]; omega))
    · intro i r0 hs0 hrst_ne
      rcases hslot_rel i r0 hs0 with ⟨hi_eq, hr_eq⟩ | ⟨_, hs⟩
      · subst i; subst r0; exact hok.pending_reset_tracked hrst_ne
      · exact hDue.pending_reset_tracked i r0 hs hrst_ne
    · intro i r0 inc0 hact_i hnot_np
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨_, hact0⟩
      · subst i; subst r0; subst inc0; exact hok.pending_report_pullable hnot_np
      · obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0 hact0 hnot_np
        exact ⟨h1, by simp [hs'_rep, h2]⟩
  -- 7. `Allowed` and `Kept`.
  have unmatched : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (l ++ es) (tcpCookieTags cookieKey) := by
    apply unmatchedIcmpOk_append hrel.kept.allowed.2.2.2.2.1
    intro event member time error equal
    rcases List.mem_cons.mp member with same | member
    · rw [same] at equal
      cases equal
    · rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases equal
  have hall_exact : r.Allowed (l ++ es) := by
    obtain ⟨ost, host, -⟩ := hq'.owed_match
    obtain ⟨prs, hprs, -⟩ := hq'.pending_reports_match
    exact ⟨⟨cs', hR'⟩, ⟨ost, host⟩, ⟨prs, hprs⟩, hnd', unmatched,
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hrel.kept.allowed.2.2.2.2.2.2 (by
        intro event member
        rcases List.mem_cons.mp member with same | member
        · rw [same]; rfl
        · rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) (by
        intro event member
        rcases List.mem_cons.mp member with same | member
        · rw [same]; rfl
        · rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)⟩
  have hif := iface_rest (deviceMtu := deviceMtu) (receiveBytes := config.receive_bytes) (key := key) (cookieKey := cookieKey) hrest
  have hkept' : Kept r tcpReading (l ++ es) (h ++ [.below b]) :=
    kept_snoc_arrive_burst hrel.kept b nm inc.pair x m hb hif.1 hif.2.1 hif.2.2.1 hif.2.2.2
      hall_exact
  -- 8. `OnTime`.
  have hot' : OnTime r l es t t := by
    intro hrec
    refine recoverable_of_tcpTopInv_step hrec hclk hR hRows hclk' hq' hR' hRows'
      hsub_old hle_l (by rw [hlat']) ?_ ?_ unmatched
      (pathAndReceiveOk_append (TcpLayerTopRecoverable.pathAndReceiveOk_of_recoverable hrec) (by
        intro event member
        rcases List.mem_cons.mp member with same | member
        · rw [same]; rfl
        · rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) (by
        intro event member
        rcases List.mem_cons.mp member with same | member
        · rw [same]; rfl
        · rcases hrest event member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl))
    · intro i r0 inc0 hact_i
      rcases hact_to_old i r0 inc0 hact_i with ⟨hi_eq, hr_eq, hinc_eq⟩ | ⟨hne_i, hact0⟩
      · subst i; subst r0; subst inc0
        right
        rw [hrec_id']
        exact hack' hrec
      · left
        exact ⟨hcs'_other _ (hother_id_ne i r0 hne_i), hact0.2.2.2.in_names⟩
    · intro nm0 hnm0 inc0 hinc0 hno
      have hnm_l := (hnames_eq nm0).mp hnm0
      have hinc_l : inc0 ∈ cs nm0 := by
        by_cases heq : nm0 = nm
        · subst heq
          rw [hcs'_nm, List.mem_append, List.mem_singleton] at hinc0
          rcases hinc0 with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exact absurd ⟨at_, row', hslot_at', hst'_cl, hrec_id', hmatch'⟩ hno
        · rw [hcs'_other nm0 heq] at hinc0; exact hinc0
      have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, _, _, _, hm0⟩
        have hend_t := (hRows'.closed_inc_ended nm0 hnm0 inc0 hinc0 hno).1
        rw [hm0.not_ended] at hend_t; cases hend_t
      exact Or.inl ⟨hnm_l, hinc_l, hno_l⟩
  have noOpenReceive : NoOpenOrTimer (toHostLog [procEv nm inc.pair x m]) :=
    NoOpenOrTimer.conn (by intro _ _ _ _ equal; cases equal)
  have noActiveOpen : NoOpenOrTimer (toHostLog es) :=
    noOpenReceive.appendCalls (internalConnEvs_no_active_open hrest)
  exact ⟨⟨hkept', hclk', hq', ⟨cs', hR', hRows', hNB', hDue'⟩,
    hrel.only_logged.appendCalls stepLogged,
    hrel.opened.appendCalls noActiveOpen⟩, hat', hot', hRows', hNB', hDue'⟩


end TcpLayerTopDataGeneralProcHost
