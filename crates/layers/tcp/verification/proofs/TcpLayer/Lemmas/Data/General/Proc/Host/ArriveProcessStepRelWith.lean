import TcpLayer.Lemmas.Frame.FirstValues
import RfcFormTcpCalls.LastRules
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
import TcpLayer.Lemmas.Late.Window.TimeWaitStays
import TcpLayer.Lemmas.NothingLeft.FinSent
import TcpLayer.Lemmas.Timers.Tick.Ecn.Rfc.EcnHoldReleasedOk
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Frame.Host.Rel
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Changed
import TcpLayer.Lemmas.Frame.SendsCovered
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Handshake.TimersKept
import TcpLayer.Lemmas.PeerFirstSyn
import TcpLayer.Lemmas.Calls.HeldSyn

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataKept TcpLayerTopDataHostBurst TcpLayerTopDataRelOnTime
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows TcpLayerTopFrameHostRel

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
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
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
    (hR' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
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
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s'
      (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc')
    (pawsKept : inc'.agreed.pawsEnabled = true)
    (agreedKept : (TcpProtoSpec.peerSyn inc.proto).isSome = true →
      TcpLayerTopAgreedSameBase.Same inc.agreed inc'.agreed inc.proto)
    (takesFirst : TcpProtoSpec.peerSyn inc.proto = none → TakesFirst inc'.agreed inc'.proto)
    (handoffIssued : row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none)
    (refused : x.d.action ≠ .process → row'.state ≠ .SynReceived → CountKept row row')
    (hs'_gen : s'.generation = s.generation := by first | rfl | assumption)
    (hs'_ck : s'.cookies = s.cookies := by first | rfl | assumption)
    (hs'_dev : s'.device_mtu = s.device_mtu := by first | rfl | assumption)
    (start : inc'.start = inc.start := by rfl) :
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
  replace refused : _ → (TcpEffect.waitedRow row').state ≠ _ → CountKept row (TcpEffect.waitedRow row') :=
    fun other opened counts =>
      have ⟨una, window, kept⟩ := refused other opened counts
      ⟨una, window, fun counts => (kept counts).imp_right fun kept off =>
        (kept off).imp_right (congrArg UScalar.val (TimersWaited.of_waited row').retransmit).trans_le⟩
  replace closing : ((TcpEffect.waitedRow row').cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 →
      TwLive s.deferred_at (TcpEffect.waitedRow row') :=
    fun deferred => (closing deferred).frame rfl (TimersWaited.of_waited row').time_wait rfl
  generalize TcpEffect.waitedRow row' = row' at *
  have live : row.state ≠ .Closed := fun closed => by rw [closed] at hft; exact hft
  have hst'_ft : HasFourTuple row'.state := by cases state : row'.state <;> trivial
  have hwf' := hok.slot_wf.connected hst'_ft
  have same : slotRecordId at_ row' = slotRecordId at_ row := by simp only [slotRecordId, hgen]
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row' inc' :=
    same ▸ hwf'.matched.1
  have clk : s'.clock.val = t := hs'_clk.trans (congrArg (max (callTime now)) hrel.clock_inv.clock_eq)
  have times : ∀ e ∈ es, e.time = some s'.clock.val := fun e member =>
    (time_burst hrest e member).trans (congrArg some (hxt.trans clk.symm))
  -- The step, and what it leaves alone.
  have moved : SlotStep deviceMtu mem laws s s' cs cs' l es s'.clock.val at_ row row' init inc inc' :=
    { slot := hslot, at_row := hs'_at, count := hs'_cnt, other := hs'_other
      generation_eq := hgen, places := hok.places, host_generation := hs'_gen
      cs_nm := hcs_nm, cs'_nm := hcs'_nm, cs'_other := hcs'_other
      start_eq := start, carried_eq := hcarried', match0 := hmatch0
      pair_eq := by rw [← hmatch'.pair_eq hst'_ft, ← hmatch0.pair_eq hft, hends]
      quiet := by rw [clk.trans hxt.symm]; exact quietOf_burst hrest
      clk_le := hs'_clk ▸ Nat.le_max_right _ _
      reports_owed := fun on => by rw [hs'_rep, on]; rfl }
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem { s with clock := s'.clock } s' at_ row' :=
    { clock := rfl, owed := hs'_owed, owed_start := hs'_start, owed_len := hs'_len, key_eq := hs'_key
      generation := hs'_gen, turn := hs'_turn, deferred_mask := hs'_dm, deferred_at := hs'_da, count := hs'_cnt
      other := hs'_other, at_row := hs'_at, cookies := hs'_ck, device_mtu := hs'_dev }
  have was := active_before moved live
  have named := (names_after moved _).mpr hmatch0.in_names
  have later : x.seg.isInitialSyn = true → x.d.action = .process → x.d.activeOpen = true := by
    obtain ⟨_, whole, -⟩ := burst
    obtain ⟨_, -, -, held⟩ := (hR.1 _ hmatch0.in_names).2.2.2.2.2.2.2.2 inc (inc_mem moved)
    obtain ⟨_, -, -, grown⟩ := (hR'.1 _ named).2.2.2.2.2.2.2.2 inc' (by rw [hcs'_nm]; simp)
    refine TcpLayerCalls.activeOpen_of_held held (whole ▸ grown) hmatch0.not_ended ?_
    rw [← HostCalls.Uniq.recordAt_tcbs (hR.1 _ hmatch0.in_names) (by rw [hcs_nm, List.getLast?_concat]),
      TcpLayerTopHandshakeArriveDispatch.recordAt_tcb hR hRows hslot hft]
    exact List.cons_ne_nil _ _
  have clock' : ClockInv mem laws config key cookieKey deviceMtu s' (l ++ es) :=
    clock_after moved update hrel.clock_inv (hs'_clk ▸ hrel.clock_inv.call_max_lt_far now) (.inr (List.cons_ne_nil _ _))
      times (.cons (.of_received later) (internalConnEvs_owe_nothing hrest)) hnow'.le hok.ecn_hold_clock hok.fresh_isn
  -- The host's queue.
  obtain ⟨_, -, -, flags, -⟩ := hrel.host_queue.pending_reports_match
  have queue' : HostQueueInv mem laws s' (l ++ es) := by
    refine queue_after moved update hrel.host_queue live
      (.inl ⟨(hok.live_no_reset hst'_cl).trans (hRows.live_no_reset at_ row hslot live).symm, fun st e member => ?_⟩)
      (fun _ bit =>
        have put := hdef' ▸ bit
        have before := hrel.host_queue.put_off_le hrel.clock_inv hslot live put
        ⟨put, fun past => past.of_arrival step (closing bit) (hRows.slot_wf at_ row hslot).deferred_first
          (hDue.window_waits at_ row inc was).opening hwf'.rto_min (hnow' ▸ before.trans moved.clk_le)
          (before.trans_lt hrel.clock_inv.clock_lt_far) (hwf'.una_le_next.trans hwf'.next_le_max)⟩)
      (fun prs read once held => ?_) ?_
      (fun off => (by simpa only [Bool.or_eq_false_iff, and_assoc] using hs'_rep.symm.trans off :
        s.reports_owed = false ∧ row.reports.pending = false ∧ row'.reports.pending = false).2.2)
      hs'_adv.trans (fun off => hadv_row.trans (hrel.host_queue.advice_owed_sound (hs'_adv.symm.trans off) at_ row hslot))
    · rcases List.mem_cons.mp member with rfl | member
      · rfl
      · exact internalConnEv_owedStep st (hrest e member)
    · cases urg with
      | none =>
        refine ⟨prs, pendingReports_append_burst hrest (hno_rep rfl) read, once, fun n r => ?_⟩
        rw [(hrep_row rfl).2, ← held]
        by_cases here : n = slotRecordId at_ row
        · subst here; simp
        · simp [here]
      | some n =>
        have urgent := hurgent_row n rfl
        exact ⟨_, (pendingReports_append_burst_reports hrest read).trans
            (congrArg (pendingReportsFrom prs) (hurgent_events n rfl)),
          reports_after_urgent once held (row_pending_urgent_membership urgent.close_kept urgent.icmp_kept
            urgent.r1_kept urgent.abandoned_kept urgent.urgent urgent.remaining)⟩
    · cases urg with
      | none => rw [(hrep_row rfl).1, (hrep_row rfl).2]; exact flags at_ row hslot
      | some n =>
        have urgent := hurgent_row n rfl
        exact iff_of_true urgent.pending (List.ne_nil_of_mem ((row_pending_urgent_membership urgent.close_kept
          urgent.icmp_kept urgent.r1_kept urgent.abandoned_kept urgent.urgent urgent.remaining (.urgent n)).mpr (.inl rfl)))
  -- The rows.
  have noHandOff : ∀ n tag time, HostEv.conn n tag ∈ toHostLog es →
      tag.ev ≠ .entry (.wire (.closed time .handOff)) := by
    intro n tag time member closes
    rw [show es = [procEv (slotRecordId at_ row) inc.pair x m] ++ rest from rfl, toHostLog_append] at member
    rcases List.mem_append.mp member with receive | internal
    · simp only [procEv, toHostLog, List.mem_singleton, HostEv.conn.injEq] at receive
      rw [receive.2] at closes
      cases closes
    · exact internalConnEvs_no_handoff hrest n tag time internal closes
  have changed : ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ es) at_ row' inc' :=
    { same.symm ▸ hok.toRowClauses with
      reopen_no_syn_data := fun y m reopened => hRows.reopen_no_syn_data _ hmatch0.in_names inc (inc_mem moved) y m
        (by rw [← start, ← hcarried']; exact reopened)
      listen_start_clean := fun next => (nextStart_ne_listen _ hmatch'.not_ended next).elim
      all_syns_ws := hsyns'
      slot_wf := by
        rw [same]
        exact { hok.slot_wf with
          listener := (hst'_lis · |>.elim)
          connected := fun four => { hok.slot_wf.connected four with
            matched := ⟨inc', by rw [hcs'_nm, List.getLast?_concat], hmatch', hwf'.matched.2⟩ } }
      closed_inc_ended := fun unowned => (unowned ⟨at_, row', slot_at moved, hst'_cl, rfl, same.symm ▸ hmatch'⟩).elim
      reopen_saved_sync := fun _ fromTw => absurd (hok.from_tw_clear.symm.trans fromTw) Bool.false_ne_true }
  have pairs : ChangedPairs mem s' at_ row' := ⟨fun j r away found _ four => by
    rcases slot_after moved j r found with ⟨rfl, -⟩ | ⟨-, found⟩
    · exact (away rfl).elim
    · rw [hends]; exact hRows.unique_tcb at_ j row r away hslot found hft four⟩
  have grownProto := proto_grown moved hR hR'
  have rows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) := by
    refine rowsInv_after_agreed moved hR hRows hR' clock' changed pairs live agreedKept pawsKept (fun covers => ?_)
      (fun first => ?_) (fun _ fromTw => absurd (hok.from_tw_clear.symm.trans fromTw) Bool.false_ne_true)
      (fun _ _ unissued fromTw => (handoffIssued fromTw unissued).elim) noHandOff
      (·.append fun _ _ _ _ _ member => internal_keeps_none hrest _ _ _ _ _ (by simpa [es, procEv] using member))
    · obtain ⟨_, _, events⟩ := TcpLayerTopFrameSends.events_of_reads hR' named (inc := inc') (by rw [hcs'_nm]; simp)
      rw [grownProto] at events ⊢
      refine TcpLayerTopFrameSends.covers_of_arrival covers events agreedKept (quiet_record ?_ _)
      rw [show es = [procEv (slotRecordId at_ row) inc.pair x m] ++ rest from rfl, toHostLog_append, List.flatMap_append,
        List.any_append, internalConnEvs_quiet hrest]
      rfl
    · cases before : TcpProtoSpec.peerSyn inc.proto with
      | none => exact takesFirst before
      | some r =>
        obtain ⟨_, _, events⟩ := TcpLayerTopFrameSends.events_of_reads hR hmatch0.in_names (inc_mem moved)
        rw [grownProto]
        exact TcpLayerTopFrameFirsts.of_same first events before (agreedKept (by rw [before]; rfl))
  -- The row's deadlines.
  have wake : PersistWake s'.clock row' :=
    (step.persistWake (hNB.persist_at_una at_ row inc was) (hnow' ▸ moved.clk_le)).clock_mono hnow'.le
  have dues (floors' : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es)) :
      TcpLayerTopFrameHostDue.ChangedDue deviceMtu mem laws s' cs' (l ++ es) at_ row' inc' := by
    obtain ⟨_, -, -, trace'⟩ := (hR'.1 _ named).2.2.2.2.2.2.2.2 inc' (by rw [hcs'_nm]; simp)
    exact
      { owed_conn_replies := fun _ => hok.owed_conn_replies
        active_open_syn_due := fun _ => hok.active_open_syn_due
        ack_deadline_armed := fun idx rx _ => hok.ack_deadline_armed idx rx
        unacked_rto_armed := fun t0 _ => hok.unacked_rto_armed t0
        unacked_retransmit_armed := fun _ => hok.unacked_retransmit_armed
        window_waits := fun active => by
          obtain ⟨_, log, reacts⟩ := burst
          have own := hRows.slot_wf at_ row hslot
          have now := hrel.clock_inv.row_now_le at_ row hslot
          refine (hDue.window_waits at_ row inc was).of_arrival hmatch0 hmatch' hft hst'_ft (own.connected hft) hwf' step
            started (wake.clock_mono hnow'.ge) ((hRows.syn_una_iss_sync at_ row hslot hft).1)
            (fun over => by
              obtain ⟨flat, -, -, -, -, -, -, synced, -⟩ := TcpLayerTopCloseArriveCommon.timeWait_send_facts hR hRows hNB was over
              have una : row'.send.una = row.send.una := UScalar.eq_of_val_eq (Nat.le_antisymm
                ((hwf'.una_le_next.trans hwf'.next_le_max).trans_eq (congrArg UScalar.val (step.max.trans flat.symm))) step.una)
              exact TcpLayerNothingLeft.timeWait_stays hmatch0 hmatch' hst'_ft over synced una step.iss step.max
                (congrArg UScalar.val flat).le log reacts agreedKept)
            (fun opens => (rows'.syn_una_iss_sync at_ row' active.1 hst'_ft).1 (.inl opens))
            (TcpLayerNothingLeft.fin_sent_lt_max hR' rows' active.1 hst'_ft)
            (fun e old => (TcpLayerTopDataRelOnTime.inc_entries_time_le_of_host_le hR hrel.clock_inv.host_time_le hmatch0.in_names inc
              (inc_mem moved) e old).trans (hnow' ▸ moved.clk_le)) own.deferred_first
            ((hDue.resend_kept at_ row inc was).stamps.come hft) (now.trans (hnow' ▸ moved.clk_le))
            (fun over => (TcpLayerTopCloseArriveCommon.timeWait_send_clean hR' rows' floors' active over).2.2.1) log reacts
            (hnow'.trans (clk.trans hxt.symm)).le (fun e inside => ?_) agreedKept fun live rested => by
              by_cases taken : x.d.action = .process
              · refine fun counts => absurd counts (uncounted_of_processed hmatch0 hmatch' hft hst'_ft hwf' step
                  live rested log reacts taken fun acked => ?_)
                refine TcpLayerPeerFirstSyn.ack_of_processed
                  (peerSyn_of_acked hmatch0 hft ((hRows.syn_una_iss_sync at_ row hslot hft).1) acked) ((trace'.events_ok _ ?_).recv_ok) taken
                rw [show proj (entries inc'.log) = inc.proto ++ .received x :: proj _ from
                  (congrArg proj log).trans (SendStream.proj_append _ _)]
                exact HostCalls.Uniq.mem_withPrefix_split _ _ _
              · refine refused taken fun state => ?_
                have stands := hmatch'.phase_eq.symm.trans (phase_synchronized_of_established rested.1.1)
                rw [rowPhase, state] at stands
                cases stands
          have grown : entries inc'.log = entries inc.log ++
              entries ((subLog (slotRecordId at_ row) (toHostLog es)).map (·.ev)) := by
            rw [← TcpLayerTopRecoverable.entries_append]
            change entries (inc'.carried ++ inc'.own) = entries (inc.carried ++ inc.own ++ _)
            rw [List.append_assoc, ← own_grown moved hR hR', hcarried']
          have inside : e ∈ entries ((subLog (slotRecordId at_ row) (toHostLog es)).map (·.ev)) := by
            rw [← List.append_cancel_left (log.symm.trans grown)]
            exact List.mem_cons_of_mem _ inside
          obtain ⟨_, listed, at_⟩ := TcpLayerTopTimersTickEcnRfc.entry_time_mem _ e inside
          obtain ⟨tag, member, rfl⟩ := List.mem_map.mp listed
          obtain ⟨_, same, -, time⟩ := quietOf_burst hrest _ (TcpLayerTopRecoverable.mem_subLog member)
          cases same
          exact Option.some.inj (at_.symm.trans time)
        fin_queued_progress := fun _ => hok.fin_queued_progress
        fin_queued_ready := fun _ => hok.fin_queued_ready
        text_kept := fun _ => hok.text_kept
        resend_kept := fun _ => by
          obtain ⟨react, log, reacts⟩ := burst
          have wf := (hRows.slot_wf at_ row hslot).connected hft
          have max : row'.send.max = row.send.max := step.max
          refine (hDue.resend_kept at_ row inc was).of_arrival step
            hok.resend_owed hft ((hrel.clock_inv.row_now_le at_ row hslot).trans (hnow' ▸ moved.clk_le)) hwf'.rto_min log (fun _ member => ?_) (fun _ member => ?_) trace'.1 trace'.events_ok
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
        unsent_progress := fun _ => hok.unsent_progress
        pending_reset_tracked := hok.pending_reset_tracked }
  -- What the layer below and the user read.
  have nothing := iface_rest (deviceMtu := deviceMtu) (receiveBytes := config.receive_bytes) (key := key)
    (cookieKey := cookieKey) hrest
  have received : .entry (.received x m) ∈ inc'.own := by
    rw [own_grown moved hR hR']
    exact List.mem_append_right _ (by simp [es, procEv, toHostLog, subLog])
  have arrival : OnlyLogged (toHostLog [procEv (slotRecordId at_ row) inc.pair x m]) :=
    OnlyLogged.arrival (OnlyLogged.stays_of_live hmatch'.not_ended received)
  have unopened : NoOpenOrTimer (toHostLog [procEv (slotRecordId at_ row) inc.pair x m]) := .conn nofun
  obtain ⟨rel', floors', due'⟩ := rel_after moved hrel hR' hRows hNB hDue clock' queue'
    (h' := h ++ [Calls.Ev.below b])
    { kept := kept_snoc_arrive_burst hrel.kept b (slotRecordId at_ row) inc.pair x m hb nothing.1 nothing.2.1 nothing.2.2.1 nothing.2.2.2
      noIcmp := List.forall_mem_cons.mpr ⟨nofun, fun e member => by
        rcases hrest e member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact nofun⟩ }
    (arrival.appendCalls (internalConnEvs_only_logged hrest))
    (hrel.opened.appendCalls (unopened.appendCalls (internalConnEvs_no_active_open hrest)))
    (List.forall_mem_cons.mpr ⟨rfl, fun e member => by
      rcases hrest e member with ⟨_, rfl, _, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩)
    (List.forall_mem_cons.mpr ⟨rfl, fun e member =>
      CallsEv.callQuiet_of_above_nil (List.flatMap_eq_nil_iff.mp nothing.2.1 e member)⟩)
    rows' (TcpLayerCookieInv.changedNotBefore_of_procRowOk hok wake) dues
  have onTime := onTime_after moved hrel rel' hR hR' hRows rows' fun recoverable => by
    rw [clk] at recoverable ⊢
    exact ⟨(hack' recoverable).1, (hst'_cl · |>.elim), fun _ => (hack' recoverable).2⟩
  rw [clk] at onTime times
  exact ⟨rel', fun e member time read => Option.some.inj (read.symm.trans (times e member)), onTime, rows', floors', due'⟩

end TcpLayerTopDataGeneralProcHost
