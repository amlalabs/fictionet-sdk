import TcpLayer.Lemmas.Close.Abort.Steps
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
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Abort.Helpers
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Close.Helpers.SlotWfOtherSlot
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Reopen.HostReadsEntriesEndsMatchPair
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.EndpointFinish.EndpointTraceUntimedAndNoPendingSnocAbortRst
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Recoverable.Step
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Reads.QuietTags
import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopCloseAbort: call_abort on a TIME-WAIT row whose timer expired -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseAbort

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## Main theorem: `call_abort` (Phase 3, Field 3) -/

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Helper for the expired-`TIME-WAIT` branch of `host_abort`: when
`time_wait_due = true`, `host_abort` ticks the `TIME-WAIT` row closed with
`CloseReport.Normal`, queues `ClosedNormally`, and refuses `ABORT` with
`ConnectionDoesNotExist`. -/
theorem call_abort_tw_expired
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (r : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r))
    (owned : TcpEffect.ownsName r nm.generation)
    {now1 : U64}
    (hnow1 : now1.val = max s.clock.val (callTime now))
    {t_rows : Rw}
    (hcall : (tcpHostApi mem).call s now (.Abort nm, data) =
      ok ((.Refused .ConnectionDoesNotExist, []),
        { s with clock := now1, rows := t_rows, reports_owed := true }))
    (htw_st : r.state = conn.State.TimeWait)
    (htw_cond : (r.timers.time_wait.val < seq.FAR.val ∧ r.timers.time_wait.val ≤ now1.val) ∨
      (now1 = seq.FAR ∧ r.tw_at_far = true))
    (hset : TcpLayerTopCloseSpec.RowSet mem s.rows t_rows nm.row
      (TcpLayerTopCloseSpec.closedRow
        { { r with now := if r.now.val < now1.val then now1 else r.now } with
          reports := { r.reports with close := conn.CloseReport.Normal, pending := true } })) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Abort nm, data)
      (TcpLayerTopRowsInvPlus.abortSteps mem s nm data) := by
  have hle : s.clock.val ≤ now1.val := by omega
  have hne_cl : r.state ≠ conn.State.Closed := by rw [htw_st]; simp
  have hft : HasFourTuple r.state := by simp [HasFourTuple, htw_st]
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
  have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by unfold slotRecordId; rw [owned.1]
  set nmId := slotRecordId nm.row r
  have hwfI := hrows.slot_wf nm.row r hslI
  obtain ⟨inc, hlast, hm, _⟩ := (hwfI.connected hft).matched
  obtain ⟨pre, hcs_eq⟩ := List.getLast?_eq_some_iff.mp hlast
  have hinc_mem : inc ∈ cs nmId := List.mem_of_getLast? hlast
  obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
  have hX := now_bump r now1
  rw [← hXdef] at hX
  have hXle : X.val ≤ now1.val := hX.2 (Nat.le_trans (hc.row_now_le _ r hslI) hle)
  have hlive_nr : r.reset = conn.Reset.None := hrows.live_no_reset nm.row r hslI hne_cl
  obtain ⟨r1, hr1_eq⟩ : ∃ r1 : conn.Conn Bf Rn, r1 =
    TcpLayerTopCloseSpec.closedRow
      { { r with now := X } with
        reports := { r.reports with close := conn.CloseReport.Normal, pending := true } } := ⟨_, rfl⟩
  have hst1 : r1.state = conn.State.Closed := by rw [hr1_eq]
  have htim1 : r1.timers = conn.Timers.NONE := by rw [hr1_eq]
  have hgen1 : r1.generation = r.generation := by rw [hr1_eq]
  have hnow1_r : r1.now = X := by rw [hr1_eq]
  have hset1 : TcpLayerTopCloseSpec.RowSet mem s.rows t_rows nm.row r1 := by
    rw [hr1_eq, hXdef]; exact hset
  set s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t_rows, reports_owed := true }
  set t : Nat := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
  have ht_eq : t = now1.val := by
    show max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t := Nat.le_max_right _ _
  have hhost_le : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := fun e he ta hta =>
    Nat.le_trans (hc.host_time_le e he ta hta) (by omega)
  have htr_le : ∀ x ∈ entries inc.log, x.time ≤ t :=
    entries_time_le_of_host hreads hm.in_names hinc_mem hhost_le
  obtain ⟨net, hnet, hev_inc, htr_inc⟩ := (hreads.1 nmId hm.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hev_snoc : ∀ {c0 : Inc Msg} {e0 : Ev Msg},
      (∀ x ∈ c0.own, x.Ok net) → e0.Ok net →
      ∀ x ∈ (TcpLayerTopRecoverable.extendLast c0 e0).own, x.Ok net := by
    intro c0 e0 h0 he0 x hx
    simp only [TcpLayerTopRecoverable.extendLast, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h0 x hx
    · exact he0
  have htw_proto : timeWait inc.agreed inc.proto = true := by
    have h0 := (hm.state_sync hft).1
    simpa [htw_st] using h0
  have htw_anchor_le : twAnchor inc.agreed inc.proto + 2 * mslMs ≤ t := by
    obtain ⟨htw_min, htw_far⟩ := hnb.time_wait_exact nm.row r inc ⟨hslI, hne_cl, hlast, hm⟩ htw_st
    rcases htw_cond with ⟨hlt_f, hle_n⟩ | ⟨heq_f, hfar_t⟩
    · rw [htw_min] at hlt_f hle_n
      generalize seq.FAR.val = F at hlt_f hle_n
      omega
    · have hdec : twAnchor inc.agreed inc.proto + 2 * mslMs = seq.FAR.val := by
        simpa [hfar_t] using htw_far.symm
      rw [heq_f] at ht_eq; rw [ht_eq, hdec]
  have hvalid1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
      (proj (entries inc.log ++ [.wire (.closed t .timeWaitDone)])) := by
    rw [proj_snoc_closed]
    apply validTraceUntimed_snoc_closed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 inc.agreed
      inc.proto t .timeWaitDone htr_inc.2.2.2.2.1
      (fun e he => by
        obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp he
        have := htr_le en hen
        cases en with
        | user _ uc => cases uc <;> simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | sent _ _ | received _ _ | wire _ => simp [Entry.event?] at hpr; subst hpr; simpa [Entry.time, Event.time] using this
        | _ => simp [Entry.event?] at hpr)
      hm.not_ended hm.not_awaiting_rst
      (fun h => by rw [hm.not_pending_abort] at h; cases h)
      (fun hla _ => by have h0 := (hm.state_sync hft).2.2.1; simp [htw_st] at h0; rw [h0] at hla; cases hla)
      (fun _ _ => rfl)
      ⟨htw_proto, htw_anchor_le⟩
  have htr1 := TcpLayerTopRecoverable.endpointTraceUntimed_snoc_closed_normal net inc.agreed
    (entries inc.log) inc.start.isReopened t .timeWaitDone (Or.inr (Or.inl rfl))
    htr_inc hm.no_pending_obl hm.no_abort_call htr_le hvalid1
  obtain ⟨htr2, hno2⟩ := TcpLayerTopRecoverable.endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    net inc.agreed (entries inc.log) inc.start.isReopened t .timeWaitDone (Or.inr (Or.inl rfl))
    htr1 hm.no_pending_obl htr_le
  set e1 : Ev Msg := .entry (.wire (.closed t .timeWaitDone))
  set e2 : Ev Msg := .entry (.report t .closedNormally)
  set x1 : Tagged Msg := { pair := none, opens := none, ev := e1 }
  set x2 : Tagged Msg := { pair := none, opens := none, ev := e2 }
  set inc1 := TcpLayerTopRecoverable.extendLast inc e1
  set inc2 := TcpLayerTopRecoverable.extendLast inc1 e2
  set cs' := TcpLayerTopRecoverable.csSnoc
    (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) nmId pre inc1 e2
  set es : List (CallsEv Msg) :=
    [.host (.conn nmId x1), .queueReport nmId t .closedNormally,
     .hostRefused t (.call nmId .abort) .connectionDoesNotExist]
  have hhost_eq : toHostLog (l ++ es) = toHostLog l ++ [x1, x2].map (HostEv.conn nmId) := by
    rw [toHostLog_append]; rfl
  have hinc1_ent : entries inc1.log = entries inc.log ++ [.wire (.closed t .timeWaitDone)] :=
    entries_extendLast_entry inc (.wire (.closed t .timeWaitDone))
  have hinc1_proto : inc1.proto = inc.proto ++ [.closed t .timeWaitDone] := by
    show proj (entries inc1.log) = proj (entries inc.log) ++ [.closed t .timeWaitDone]
    rw [hinc1_ent, proj_snoc_closed]
  have hinc2_ent : entries inc2.log =
      (entries inc.log ++ [.wire (.closed t .timeWaitDone)]) ++ [.report t .closedNormally] := by
    rw [entries_extendLast_entry, hinc1_ent]
  have hinc2_proto : inc2.proto = inc.proto ++ [.closed t .timeWaitDone] := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ [.closed t .timeWaitDone]
    rw [hinc2_ent, TcpLayerTopCloseUserRfc.proj_snoc_report, proj_snoc_closed]
  have hend2 : ended inc2.proto = true := by
    rw [hinc2_proto]; exact ended_snoc_closed inc.proto t .timeWaitDone
  have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
  have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
  have hinc2_eq : TcpLayerTopTimersTickReads.extendMany inc [e1, e2] = inc2 := by
    show ({ inc with own := inc.own ++ [e1, e2] } : Inc Msg) =
      { inc with own := (inc.own ++ [e1]) ++ [e2] }
    rw [List.append_assoc]
    rfl
  have hcs_fun : TcpLayerTopTimersTickReads.csAppend cs nmId pre inc [e1, e2] = cs' := by
    funext n
    by_cases hn : n = nmId
    · rw [hn, hcs'_nm]
      show (if nmId = nmId then pre ++ [TcpLayerTopTimersTickReads.extendMany inc [e1, e2]]
        else cs nmId) = _
      simp only [↓reduceIte, hinc2_eq]
    · rw [hcs'_ne n hn]
      show (if n = nmId then pre ++ [TcpLayerTopTimersTickReads.extendMany inc [e1, e2]]
        else cs n) = _
      simp only [hn, ↓reduceIte]
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs nmId inc) (hostHandedOff (toHostLog l) cs nmId inc) :=
    ⟨net, hnet, hev2, by rw [hinc2_ent]; exact_flag htr2⟩
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' (tcpCookieTags cookieKey) := by
    rw [hhost_eq, ← hcs_fun]
    exact TcpLayerTopTimersTickReads.hostReads_append_quiet_tags hreads hm.in_names hcs_eq
      [x1, x2] [.wire (.closed t .timeWaitDone), .report t .closedNormally] rfl hhost_le
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> trivial)
      (fun t0 he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h <;> cases h)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact tagOk_none inc.pair (.wire (.closed t .timeWaitDone)) rfl rfl rfl
        · exact tagOk_none inc.pair (.report t .closedNormally) rfl rfl rfl)
      (fun x hx _ _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> trivial)
      (fun _ => by
        show nextStart (TcpLayerTopTimersTickReads.extendMany inc [e1, e2]).toConn = .fresh
        rw [hinc2_eq]
        unfold nextStart
        rw [show inc2.toConn.proto = inc2.proto from rfl, hinc2_proto,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      hrows.handOffs_complete
      (fun u he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h <;> cases h)
      (by
        show (TcpLayerTopTimersTickReads.extendMany inc [e1, e2]).Ok _ _ _ _ _ _
        rw [hinc2_eq]
        exact hinc2_ok)
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = nm.row ∧ r' = r1) ∨ (j ≠ nm.row ∧ SlotSome mem s j r') := by
    rintro j r' ⟨n, hn, hj, hrj⟩
    rw [show s'.rows = t_rows from rfl, hset1.2 j] at hrj
    by_cases hji : j = nm.row
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inl ⟨hji, Option.some.inj (Result.ok_injective hrj.symm)⟩
    · simp only [hji, ↓reduceIte] at hrj
      exact Or.inr ⟨hji, ⟨n, by rw [← hset1.1]; exact hn, hj, hrj⟩⟩
  have hslotFwd_ne : ∀ j r0, j ≠ nm.row → SlotSome mem s j r0 → SlotSome mem s' j r0 := by
    rintro j r0 hne ⟨n, hn, hj, hrj⟩
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset1.1]; exact hn, hj,
      by rw [show s'.rows = t_rows from rfl, hset1.2 j]; simp only [hne, ↓reduceIte]; exact hrj⟩
  have hslotI' : SlotSome mem s' nm.row r1 := by
    obtain ⟨n, hn, hi, _⟩ := hslI
    exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset1.1]; exact hn, hi,
      by rw [show s'.rows = t_rows from rfl, hset1.2 nm.row]; simp⟩
  have hne_nmId : ∀ j (r0 : conn.Conn Bf Rn), j ≠ nm.row → slotRecordId j r0 ≠ nmId := by
    intro j r0 hji hid
    exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj hid))
  obtain ⟨ost, host, hlen, hk1, hnd_ab, hab1, hab2⟩ := hq.owed_match
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hq.pending_reports_match
  have host' : owedState (l ++ es) = some ost := by
    unfold owedState at host ⊢; rw [owedFrom_append, host]; rfl
  have hprs' : pendingReports (l ++ es) = some (prs ++ [(nmId, .closedNormally)]) := by
    unfold pendingReports at hprs ⊢; rw [pendingReportsFrom_append, hprs]
    simp [es, pendingReportsFrom, reportsStep, upsertReport_closedNormally]
  have hcl_none : r.reports.close = conn.CloseReport.None := hrows.live_no_close_report nm.row r hslI hne_cl
  have hrpr1 : rowPendingReports r1 = .closedNormally :: rowPendingReports r := by
    unfold rowPendingReports; rw [hr1_eq]; simp [hcl_none]
  have hnot_mem_prs : (nmId, Report.closedNormally) ∉ prs := by
    intro hmem
    obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 nmId .closedNormally).mp hmem
    by_cases hji : j = nm.row
    · subst hji
      obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
      rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
      unfold rowPendingReports at hrj; simp [hcl_none] at hrj
    · exact hne_nmId j rj hji hidj
  have hpnd' : (prs ++ [(nmId, Report.closedNormally)]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hpnd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    exact hnot_mem_prs hx
  have hnd_es : NonDecreasing (l ++ es) := by
    have h1 : NonDecreasing (l ++ [.host (.conn nmId x1)]) := by
      have := nonDecreasing_insert (l := l) (m := []) (e := .host (.conn nmId x1)) (t := t)
        (by simpa using hc.non_decreasing) rfl
        (fun x hx tx' htx' => Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt)
        (fun _ h => by cases h)
      simpa using this
    have h2 : NonDecreasing ((l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId t .closedNormally]) := by
      have := nonDecreasing_insert (l := l ++ [.host (.conn nmId x1)]) (m := [])
        (e := .queueReport nmId t .closedNormally) (t := t) (by simpa using h1) rfl
        (fun x hx tx' htx' => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
          · simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, Event.time] at htx'; omega)
        (fun _ h => by cases h)
      simpa using this
    have h3 : NonDecreasing (((l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId t .closedNormally]) ++
        [.hostRefused t (.call nmId .abort) .connectionDoesNotExist]) := by
      have := nonDecreasing_insert
        (l := (l ++ [.host (.conn nmId x1)]) ++ [.queueReport nmId t .closedNormally])
        (m := []) (e := .hostRefused t (.call nmId .abort) .connectionDoesNotExist) (t := t)
        (by simpa using h2) rfl
        (fun x hx tx' htx' => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact Nat.le_trans (time_le_latest config.receive_bytes key l x hx tx' htx') hlt
            · simp [CallsEv.time, HostEv.time, x1, e1, Ev.time, Entry.time, Event.time] at htx'; omega
          · simp [CallsEv.time] at htx'; omega)
        (fun _ h => by cases h)
      simpa using this
    simpa [es, List.append_assoc] using h3
  have hlat' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) = t := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest es = t := by
      simp [es, tcpHostForm, HostCalls.form, Machines.Rfc.latest, CallsEv.time, HostEv.time,
        x1, e1, Ev.time, Entry.time, Event.time]
    rw [hlat_es]; exact Nat.max_eq_right hlt
  have hhost_le' : ∀ e ∈ toHostLog (l ++ es), ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta
    rw [hhost_eq, List.mem_append] at he
    rcases he with h0 | h0
    · exact hhost_le e h0 ta hta
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl <;>
        (simp [x1, x2, e1, e2, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega)
  have hkept' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ es)
      (h ++ [.above (.call (.Abort nm, data)),
             .up (.answer (.Refused .ConnectionDoesNotExist, []))]) := by
    obtain ⟨⟨-, -, -, -, hicmp_k, -, hpathOk⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR2⟩, ⟨ost, host'⟩, ⟨_, hprs'⟩, hnd_es,
      unmatchedIcmpOk_append hicmp_k (by simp [es]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      pathAndReceiveOk_append hpathOk (by simp [es, CallsEv.sizeQuiet])⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below,
        x1, e1, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
        x1, e1, TcpProtoSpec.Ev.above, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Abort nm, data)),
            .up (.answer (.Refused .ConnectionDoesNotExist, []))]) =
          ups h ++ [.answer (.Refused .ConnectionDoesNotExist, [])] := by
        simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeUp l ++ [.user nmId (.refused .connectionDoesNotExist)] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; rfl
      rw [hups, hmade]
      exact forall₂_append hu (.cons (Or.inr ⟨nmId, .connectionDoesNotExist, trivial, rfl⟩) .nil)
    · have hdowns : downs (h ++ [.above (.call (.Abort nm, data)),
            .up (.answer (.Refused .ConnectionDoesNotExist, []))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down,
          x1, e1, TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hcm_r1 : ColdMaskSound r1 := by
    have h0 := hrows.cold_mask_sound nm.row r hslI
    have hcd := coldMask_clear_deferred_iw r.cold_mask
    have htx_imp : coldTx r1 = true → coldTx r = true := by
      intro htx; unfold coldTx at htx ⊢; rw [hr1_eq] at htx
      simp only [Bool.false_and, Bool.or_false, Bool.or_eq_true] at htx ⊢
      rcases htx with ((((((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)|h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hrx_imp : coldRx r1 = true → coldRx r = true := by
      intro hrx; unfold coldRx at hrx ⊢; rw [hr1_eq] at hrx
      simp only [TcpLayerTopCloseSpec.reopenStateNoneVal, Bool.or_false, Bool.or_eq_true] at hrx ⊢
      rcases hrx with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact ⟨fun htx => by rw [hr1_eq]; exact hcd.2.1 (h0.1 (htx_imp htx)),
      fun hrx => by rw [hr1_eq]; exact hcd.2.2 (h0.2 (hrx_imp hrx))⟩
  have hwf_r1 : SlotWf laws config deviceMtu cs' (l ++ es) nm.row r1 :=
    { recv_ring := by rw [hr1_eq]; exact hwfI.recv_ring
      send_ring := by rw [hr1_eq]; exact hwfI.send_ring
      recv_storage := by rw [hr1_eq]; exact hwfI.recv_storage
      send_storage := by rw [hr1_eq]; exact hwfI.send_storage
      early_rows := by rw [hr1_eq]; exact hwfI.early_rows
      sacked_rows := by rw [hr1_eq]; exact hwfI.sacked_rows
      sack_board := by rw [hr1_eq]; exact hwfI.sack_board
      early_runs := by rw [hr1_eq]; exact hwfI.early_runs
      ack_delay_le := by rw [hr1_eq]; exact hwfI.ack_delay_le
      challenge_le := by rw [hr1_eq]; exact hwfI.challenge_le
      keep_alive_ms_ok := by rw [hr1_eq]; exact hwfI.keep_alive_ms_ok
      user_timeout_ms_ok := by rw [hr1_eq]; exact hwfI.user_timeout_ms_ok
      keep_alive_intvl_ms_ok := by rw [hr1_eq]; exact hwfI.keep_alive_intvl_ms_ok
      keep_alive_probes_ok := by rw [hr1_eq]; exact hwfI.keep_alive_probes_ok
      idle_off_iff := by rw [hr1_eq]; exact hwfI.idle_off_iff
      closed := fun _ => ⟨by rw [hr1_eq, hlive_nr]; rfl, by rw [htim1]; simp [conn.Timers.NONE_eq],
        by rw [hr1_eq]; exact (coldMask_clear_deferred_iw r.cold_mask).1⟩
      listener := fun h0 => by rw [hst1] at h0; cases h0
      connected := fun h0 => by rw [hst1] at h0; cases h0
      flight := by rw [hr1_eq]; exact FlightSlotWf.of_cleared _ _ _ _ _ _
      initial_none := by rw [hr1_eq]; exact hwfI.initial_none
      listener_empty := fun h0 => by rw [hst1] at h0; cases h0 }
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    intro n hn c hc' hnc
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.all_syns_ws nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hnc
      · have hos : ourSyns inc2.proto = ourSyns inc.proto := by rw [hinc2_proto, ourSyns_snoc_closed]
        have hrxs2 : rxs inc2.proto = rxs inc.proto := by
          rw [hinc2_proto]; unfold rxs; rw [List.filterMap_append]; simp [Event.rx?]
        have hcr : crossingSyns inc2.proto = crossingSyns inc.proto := by
          unfold crossingSyns; rw [hos, hrxs2]
        rw [hcr] at hnc; rw [hos]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hactBack : ∀ j r' c, ActiveRowInc deviceMtu mem laws s' cs' (l ++ es) j r' c →
      j ≠ nm.row ∧ ActiveRowInc deviceMtu mem laws s cs l j r' c := by
    rintro j r' c ⟨hsl', hst', hlast', hrmi'⟩
    rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
    · exact absurd hst1 hst'
    · have hnid := hne_nmId j r' hji
      rw [hcs'_ne _ hnid] at hlast'
      exact ⟨hji, hsl0, hst', hlast', rmi_other_slot_back hnid hhost_eq hrmi'⟩
  have hreop' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      ∀ y m, (c.start = .reopened ∧
        c.carried.getLast? = some (.entry (.received y m))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro n hn c hc' y m hcar
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.reopen_no_syn_data nmId hm.in_names c (by rw [hcs_eq]; exact List.mem_append_left _ hpre) y m hcar
      · exact hrows.reopen_no_syn_data nmId hm.in_names inc hinc_mem y m hcar
    · rw [hcs'_ne n hnn] at hc'; exact hrows.reopen_no_syn_data n hn0 c hc' y m hcar
  have hclk' : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' (l ++ es) := by
    refine hc.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
      case count => rw [show s'.rows = t_rows from rfl, hset1.1]
    · clock_rest
      case clock_lt_far => show now1.val < seq.FAR.val; rw [← ht_eq]; exact hc.call_lt_far now
      case non_decreasing => exact hnd_es
      case clock_eq => rw [hlat', ht_eq]
      case host_time_le => intro e he ta hta; rw [show s'.clock.val = t from ht_eq.symm]; exact hhost_le' e he ta hta
      case row_now_le =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hnow1_r]; exact hXle
        · exact Nat.le_trans (hc.row_now_le j r' hsl0) hle
      case row_ecn_hold_clock =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact EcnHoldClock.of_closed hst1
        · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hle
      case row_fresh_isn =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact FreshIsnClock.of_closed hst1
        · exact (hc.row_fresh_isn j r' previous).clock_mono hle
  have hq' : HostQueueInv mem laws s' (l ++ es) := {
    owed_match := ⟨ost, host', hlen, hk1, hnd_ab,
      fun n en hm0 => by
        obtain ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslj, hidj, hrstj, hmatj⟩ := hab1 n en hm0
        by_cases hji : j = nm.row
        · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
          rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
          rw [hlive_nr] at hrstj; cases hrstj
        · exact ⟨j, rj, ends, seqNo, tos0, hop0, tsp, tsv, tse, hslotFwd_ne j rj hji hslj, hidj, hrstj, hmatj⟩,
      fun j r' ends seqNo tos0 hop0 tsp tsv tse hsl hrst' => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hr1_eq, hlive_nr] at hrst'; cases hrst'
        · exact hab2 j r' ends seqNo tos0 hop0 tsp tsv tse hsl0 hrst'⟩
    deferred_rows_sync := fun ⟨j, r', hsl, hst', hcd'⟩ => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst', hcd'⟩
    deferred_row_logged := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · exact List.mem_append_left _ (hq.deferred_row_logged j r' hsl0 hst' hcd')
    deferred_tw_live := fun j r' hsl hst' hcd' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst'
      · deferred_tw (hq.deferred_tw_live j r' hsl0 hst' hcd')
    deferred_owed_imp := hq.deferred_owed_imp
    deferred_mask_bits := hq.deferred_mask_bits
    deferred_at_far := hq.deferred_at_far
    reports_owed_sound := fun hb0 => by simp [s'] at hb0
    advice_owed_sound := fun hao j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]; exact hq.advice_owed_sound hao nm.row r hslI
      · exact hq.advice_owed_sound hao j r' hsl0
    pending_reports_match := ⟨prs ++ [(nmId, .closedNormally)], hprs', hpnd',
      fun j r' hsl => by
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
        · rw [hrpr1, hr1_eq]; simp
        · exact hp1 j r' hsl0,
      fun n rep => by
        rw [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h0 | h1)
          · obtain ⟨j, rj, hslj, hidj, hrj⟩ := (hp2 n rep).mp h0
            by_cases hji : j = nm.row
            · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
              rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
              exact ⟨nm.row, r1, hslotI', by unfold slotRecordId at hidj ⊢; rw [hgen1]; exact hidj,
                by rw [hrpr1]; exact List.mem_cons_of_mem _ hrj⟩
            · exact ⟨j, rj, hslotFwd_ne j rj hji hslj, hidj, hrj⟩
          · cases h1
            exact ⟨nm.row, r1, hslotI', by show slotRecordId nm.row r1 = slotRecordId nm.row r; unfold slotRecordId; rw [hgen1],
              by rw [hrpr1]; exact List.mem_cons_self ..⟩
        · rintro ⟨j, r', hsl', hid', hr'⟩
          rcases hslotBack j r' hsl' with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · have hid0 : slotRecordId nm.row r = n := by
              rw [← hid']; unfold slotRecordId; rw [hgen1]
            rw [hrpr1, List.mem_cons] at hr'
            rcases hr' with rfl | hr0
            · exact Or.inr (Prod.ext hid0.symm rfl)
            · exact Or.inl ((hp2 n rep).mpr ⟨nm.row, r, hslI, hid0, hr0⟩)
          · exact Or.inl ((hp2 n rep).mpr ⟨j, r', hsl0, hid', hr'⟩)⟩ }
  have hls' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      nextStart c.toConn = .listen → proj (entries (startPrefix c.agreed c.log)) = [] := by
    intro n hn c hc' hns
    have hn0 : n ∈ names (toHostLog l) := by
      rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
      rcases List.mem_append.mp hn with h0 | h0
      · exact h0
      · simp [names] at h0; rw [h0]; exact hm.in_names
    by_cases hnn : n = nmId
    · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
      rcases hc' with hpre | rfl
      · exact hrows.listen_start_clean nmId hm.in_names c
          (by rw [hcs_eq]; exact List.mem_append_left _ hpre) hns
      · exfalso
        have hfr : nextStart inc2.toConn = .fresh := by
          have hp : inc2.toConn.proto = inc.proto ++ [.closed t .timeWaitDone] := hinc2_proto
          unfold nextStart
          rw [hp, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          rfl
        rw [hfr] at hns; cases hns
    · rw [hcs'_ne n hnn] at hc'; exact hrows.listen_start_clean n hn0 c hc' hns
  have hnm_after : nmId ∈ names (toHostLog (l ++ es)) := by
    rw [hhost_eq, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hm.in_names
  have hinc2_mem : inc2 ∈ cs' nmId := by rw [hcs'_nm]; simp
  have hid1 : slotRecordId nm.row r1 = nmId := by
    show slotRecordId nm.row r1 = slotRecordId nm.row r
    unfold slotRecordId; rw [hgen1]
  have hstep : TcpLayerTopFrameHost.SlotStep deviceMtu mem laws s s' cs cs' l es t nm.row r r1 pre inc inc2 :=
    { slot := hslI
      at_row := by rw [show s'.rows = t_rows from rfl, hset1.2 nm.row]; simp
      count := by rw [show s'.rows = t_rows from rfl]; exact hset1.1
      other := fun j hj => by
        rw [show s'.rows = t_rows from rfl, hset1.2 j]; simp only [hj, ↓reduceIte]
      generation_eq := hgen1
      host_generation := rfl
      cs_nm := hcs_eq
      cs'_nm := hcs'_nm
      cs'_other := hcs'_ne
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hm
      quiet := fun h0 hh0 => by
        have hes : toHostLog es = [HostEv.conn nmId x1, HostEv.conn nmId x2] := rfl
        rw [hes] at hh0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh0
        rcases hh0 with rfl | rfl
        · exact ⟨x1, rfl, rfl, rfl⟩
        · exact ⟨x2, rfl, rfl, rfl⟩
      clk_le := hle
      reports_owed := fun _ => rfl }
  have hchanged : TcpLayerTopFrameHostRows.ChangedRows mem laws config key cookieKey deviceMtu s' cs' (l ++ es)
      nm.row r1 inc2 :=
    { cold_mask_sound := hcm_r1
      live_no_reset := fun hst => absurd hst1 hst
      live_no_close_report := fun hst => absurd hst1 hst
      est_fin_none := fun established => by rw [hst1] at established; cases established
      est_recv_fin := fun established => by rw [hst1] at established; cases established
      closed_fin_none := fun _ => by rw [hr1_eq]
      iss_lt := by rw [hr1_eq]; exact hrows.iss_lt nm.row r hslI
      rx_shift_eq := by rw [hr1_eq]; exact hrows.rx_shift_eq nm.row r hslI
      retrans_limits_wf := by rw [hr1_eq]; exact hrows.retrans_limits_wf nm.row r hslI
      next_rtt_default := by rw [hr1_eq]; exact hrows.next_rtt_default nm.row r hslI
      syn_una_iss_sync := fun hft' => by rw [hst1] at hft'; exact False.elim hft'
      ts_offset_sync := fun hft' => by rw [hst1] at hft'; exact False.elim hft'
      receive_shift_sync := fun hft' => by rw [hst1] at hft'; exact False.elim hft'
      pre_sync_clean := by
        refine ⟨(fun _ => by rw [hr1_eq]; exact (hwfI.connected hft).window_limit),
          (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
      send_max_le_buf := fun hft' => by rw [hst1] at hft'; exact False.elim hft'
      reopen_no_syn_data := hreop' nmId hnm_after inc2 hinc2_mem
      listen_start_clean := hls' nmId hnm_after inc2 hinc2_mem
      all_syns_ws := hall_syns' nmId hnm_after inc2 hinc2_mem
      slot_wf := hwf_r1
      closed_inc_ended := fun _ => by
        rw [hid1]
        exact TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended hend2 hnet
          (by rw [hinc2_proto]; exact owedReplies_snoc_closed _ _ t .timeWaitDone)
          (by rw [hinc2_proto]; exact pendingAbort_snoc_closed _ _ t .timeWaitDone)
          (by rw [hinc2_ent]; exact (by exact_flag hno2))
          (fun hrec' =>
            closed_inc_ack_of_recoverable hR2 (hreop' nmId hnm_after) (hls' nmId hnm_after)
              (hall_syns' nmId hnm_after inc2 hinc2_mem)
              (fun e he ta hta => by rw [hlat']; exact hhost_le' e he ta hta) hrec' hnm_after
              hinc2_mem hend2)
      reopen_saved_sync := fun hact _ => absurd hst1 hact.2.1 }
  have hrows' : RowsInv mem laws config key cookieKey deviceMtu s' cs' (l ++ es) :=
    TcpLayerTopFrameHostRows.rowsInv_after hstep hreads hrows hR2 hclk' hchanged
      { unique_tcb := fun _ _ _ _ hf1 => by rw [hst1] at hf1; cases hf1 }
      hne_cl (fun live => absurd hst1 live)
      (fun n x u member => by
        have hes : toHostLog es = [HostEv.conn nmId x1, HostEv.conn nmId x2] := rfl
        rw [hes] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with h | h
        · obtain rfl := (HostEv.conn.inj h).2
          intro same
          change (Ev.entry (.wire (.closed t .timeWaitDone)) : Ev Msg) = _ at same
          cases same
        · obtain rfl := (HostEv.conn.inj h).2
          intro same
          change (Ev.entry (.report t .closedNormally) : Ev Msg) = _ at same
          cases same)
  have hnbdue : NotBeforeInv deviceMtu mem laws s' cs' (l ++ es) ∧ DueInv deviceMtu mem laws s' cs' (l ++ es) := by
    constructor
    · exact {
        rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
        persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
        persist_at_una := fun j r' c hact =>
          (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
        time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨by rw [htim1]; simp [conn.Timers.NONE_eq], by rw [hr1_eq]⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq] at hut_ne; exact absurd rfl hut_ne
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE_eq]) hne0
          · exact hnb.idle_positive_and_eligible j r' hsl0 hne0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact closed_idle_deadlines_exact hst1 htim1 (by rw [hr1_eq]) (by rw [hr1_eq]) (by rw [hr1_eq])
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq]; exact hnb.rtt_min_floor nm.row r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1]; exact timers_none_wake_eq
          · exact hnb.timers_wake_eq j r' hsl0 }
    · exact {
        owed_conn_replies := fun j r' c hact ho =>
          owedHeld_mono (hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho) hle
        active_open_syn_due := fun j r' c hact hst hni =>
          (hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
        fin_queued_ready := fun j r' c hact h1 h2 h3 hfree =>
          hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3 hfree
        text_kept := fun j r' c hact =>
          hdue.text_kept j r' c (hactBack j r' c hact).2
        resend_kept := fun j r' c hact =>
          (hdue.resend_kept j r' c (hactBack j r' c hact).2).mono hle
        ack_deadline_armed := fun j r' c idx rx hact hrx hna hno => by
          obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed j r' c idx rx (hactBack j r' c hact).2 hrx hna hno
          refine ⟨h1, h2, h3, ?_⟩
          rcases hdisj with h0 | ⟨a, b0, hd⟩ | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl ⟨a, b0, hd.imp (ackDeferredBelow_mono (fun _ _ hx => List.mem_append_left _ hx)) (fun h1 => Nat.le_trans h1 hle)⟩)
          · exact Or.inr (Or.inr h0)
        unacked_rto_armed := fun j r' c t0 hact heo => by
          obtain ⟨h1, hdisj⟩ := hdue.unacked_rto_armed j r' c t0 (hactBack j r' c hact).2 heo
          refine ⟨h1, ?_⟩
          rcases hdisj with h0 | h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr (h0.clock_mono (by show s.clock.val ≤ now1.val; omega)))
        unacked_retransmit_armed := fun j r' c hact hlt => by
          rcases hdue.unacked_retransmit_armed j r' c (hactBack j r' c hact).2 hlt with h0 | h0 | h0
          · exact Or.inl h0
          · exact Or.inr (Or.inl (h0.clock_mono (by show s.clock.val ≤ now1.val; omega)))
          · exact Or.inr (Or.inr h0)
        zwp_armed := fun j r' c b0 hact hpw hlen0 => by
          obtain ⟨h1, h2⟩ := hdue.zwp_armed j r' c b0 (hactBack j r' c hact).2 hpw hlen0
          refine ⟨fun h0 => ?_, fun h0 => ?_⟩
          · rcases h1 h0 with h' | h' | hrt_zwp | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (Or.inl hrt_zwp))
            · exact Or.inr (Or.inr (Or.inr (h'.clock_mono (by show s.clock.val ≤ now1.val; omega))))
          · rcases h2 h0 with h' | h' | h'
            · exact Or.inl h'
            · exact Or.inr (Or.inl h')
            · exact Or.inr (Or.inr (h'.clock_mono (by show s.clock.val ≤ now1.val; omega)))
        window_waits := fun j r' c hact =>
          hdue.window_waits j r' c (hactBack j r' c hact).2
        fin_queued_progress := fun j r' c hact hfq => by
          rcases hdue.fin_queued_progress j r' c (hactBack j r' c hact).2 hfq with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega)))
        unsent_progress := fun j r' c hact hft hne hbuf huna => by
          rcases hdue.unsent_progress j r' c (hactBack j r' c hact).2 hft hne hbuf huna with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (by change seq.FAR.val ≤ now1.val + _; omega))
        pending_reset_tracked := fun j r' hsl hrst' => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq] at hrst'; exact absurd hlive_nr hrst'
          · exact hdue.pending_reset_tracked j r' hsl0 hrst'
        pending_report_pullable := fun j r' c hact hnp => by
          obtain ⟨h1, _⟩ := hdue.pending_report_pullable j r' c (hactBack j r' c hact).2 hnp
          exact ⟨h1, rfl⟩ }
  have hrel' : TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es)
      (h ++ [.above (.call (.Abort nm, data)),
             .up (.answer (.Refused .ConnectionDoesNotExist, []))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR2, hrows', hnbdue.1, hnbdue.2⟩
        only_logged := by
          rw [hhost_eq]
          apply hrel.only_logged.append
          apply OnlyLogged.taggedList
          intro tag member _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal; rfl)
        opened := by
          rw [hhost_eq]
          apply hrel.opened.append
          refine NoOpenOrTimer.taggedList ?_
          intro tag member _ _ _ _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal) }
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv deviceMtu laws s' cs' := by
    intro hrec
    obtain ⟨hcnt1, hrowsI⟩ := hset1
    exact TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hcnt1
      (fun j hj => (hrowsI j).trans (ite_eq_right hj)) hslI
      ((hrowsI nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
      (fun _ => by
        rw [show slotRecordId nm.row r1 = nmId from
          TcpLayerTopCloseRowEnd.recordId_same hgen1, hcs'_nm]
        exact TcpLayerTopCloseRowEnd.rowEnd_of_slot_deleted
          (es := [.wire (.closed t .timeWaitDone), .report t .closedNormally]) hreads hrows hslI
          hne_cl hcs_eq hm rfl (by rw [hinc2_ent]; simp) hm.not_ended hinc2_proto
          ⟨[], _, [.report t .closedNormally], rfl, rfl, rfl⟩ (by simp [proj, Entry.event?]) rfl (by simp) rfl (by rw [hr1_eq]) (by rw [hr1_eq])
          (by rw [hr1_eq]) hgen1 (by decide) (by decide)
          (by rw [hr1_eq]; dsimp only; rw [hm.release_orphaned.2]; exact ⟨nofun, nofun, nofun⟩))
  refine ⟨(.Refused .ConnectionDoesNotExist, []), s', es, by
    rw [TcpLayerTopRowsInvPlus.abortSteps_expired hrow owned hne_cl]
    simp only [TcpLayerTopRowsInvPlus.onRecord, hnm_eq]
    rfl, hcall, hrel', ?_, ?_, cs', hR2, hrows', hnbdue.1, hnbdue.2, hrecs⟩
  · intro e he t0 ht0
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> (cases ht0; rfl)
  · exact onTime_of_close_abort_step hc hreads hrows hclk' hq' hR2 hrows'
      (by change s.clock.val ≤ t; rw [ht_eq]; exact hle)
      (by change s'.clock.val ≤ t; rw [ht_eq])
      ⟨hslI, hne_cl, hlast, hm⟩ hcs_eq hcs'_nm hcs'_ne
      (fun n hn => by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names)
      rfl (fun j r' c hact => Or.inr ⟨(hactBack j r' c hact).1, hne_nmId j r' (hactBack j r' c hact).1, (hactBack j r' c hact).2⟩)
      (Or.inr ⟨[.closed t .timeWaitDone], hinc2_proto,
        (fun e he rx h0 => by rw [List.mem_singleton] at he; subst he; cases h0),
        (fun e he => by rw [List.mem_singleton] at he; subst he; rfl),
        List.cons_ne_nil _ _, hend2⟩)
        (by simp [es])
        (sized_of_quiet (by simp [es, CallsEv.sizeQuiet]))

end main

end TcpLayerTopCloseAbort
