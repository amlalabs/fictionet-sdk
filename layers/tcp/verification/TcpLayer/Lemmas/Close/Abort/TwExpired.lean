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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseAbort

/-! ## Main theorem: `call_abort` (Phase 3, Field 3) -/

section main

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Helper for the expired-`TIME-WAIT` branch of `host_abort`: when
`time_wait_due = true`, `host_abort` ticks the `TIME-WAIT` row closed with
`CloseReport.Normal`, queues `ClosedNormally`, and refuses `ABORT` with
`ConnectionDoesNotExist`. -/
theorem call_abort_tw_expired
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l)
    (r : conn.Conn Bf Rn)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some r))
    (hgen : r.generation = nm.generation)
    {now1 : U64}
    (hnow1 : now1.val = max s.clock.val (callTime now))
    {t_rows : Rw}
    (hcall : (tcpHostApi mem).call s now (.Abort nm, data, out) =
      ok ((.Refused .ConnectionDoesNotExist, out),
        { s with clock := now1, rows := t_rows, reports_owed := true }))
    (htw_st : r.state = conn.State.TimeWait)
    (htw_cond : (r.timers.time_wait.val < seq.FAR.val ∧ r.timers.time_wait.val ≤ now1.val) ∨
      (now1 = seq.FAR ∧ r.tw_at_far = true))
    (hset : TcpLayerTopCloseSpec.RowSet mem s.rows t_rows nm.row
      (TcpLayerTopCloseSpec.closedRow
        { { r with now := if r.now.val < now1.val then now1 else r.now } with
          reports := { r.reports with close := conn.CloseReport.Normal, pending := true } })) :
    TcpLayerTopRowsInvPlus.CallOblRecords mem laws config key s cs l h now (.Abort nm, data, out) := by
  have hle : s.clock.val ≤ now1.val := by omega
  have hne_cl : r.state ≠ conn.State.Closed := by rw [htw_st]; simp
  have hft : HasFourTuple r.state := by simp [HasFourTuple, htw_st]
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  have hslI : SlotSome mem s nm.row r := slot_of_row hrel hrow
  have hnm_eq : tcpNameId nm = slotRecordId nm.row r := by unfold slotRecordId; rw [hgen]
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
  set t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have ht_eq : t = now1.val := by
    show max (callTime now) ((tcpHostForm config.receive_bytes key).latest l) = now1.val
    rw [← hc.clock_eq, hnow1]; omega
  have hlt : (tcpHostForm config.receive_bytes key).latest l ≤ t := Nat.le_max_right _ _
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
  have hvalid1 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ [.wire (.closed t .timeWaitDone)])) := by
    rw [proj_snoc_closed]
    apply validTraceUntimed_snoc_closed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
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
    (entries inc.log) inc.start.isReopened t .timeWaitDone (Or.inr rfl)
    htr_inc hm.no_pending_obl hm.no_abort_call htr_le hvalid1
  obtain ⟨htr2, hno2⟩ := TcpLayerTopRecoverable.endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    net inc.agreed (entries inc.log) inc.start.isReopened t .timeWaitDone (Or.inr rfl)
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
  have hend1 : ended inc1.proto = true := by
    rw [hinc1_proto]; exact ended_snoc_closed inc.proto t .timeWaitDone
  have hend2 : ended inc2.proto = true := by
    rw [hinc2_proto]; exact ended_snoc_closed inc.proto t .timeWaitDone
  have hev1 : ∀ x ∈ inc1.own, x.Ok net := hev_snoc hev_inc trivial
  have hev2 : ∀ x ∈ inc2.own, x.Ok net := hev_snoc hev1 trivial
  have hinc1_ok : inc1.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev1, by rw [hinc1_ent]; exact htr1⟩
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    ⟨net, hnet, hev2, by rw [hinc2_ent]; exact htr2⟩
  have hre1 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc1]) :=
    incReopens_extendLast_closeAbort hreads hm.in_names hcs_eq hhost_le rfl
      (fun _ _ h => by dsimp [e1] at h; cases h)
      (fun _ h => by dsimp [e1] at h; cases h)
      (by rw [hinc1_proto, sndState_snoc_closed]) hinc1_ok
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l ++ [HostEv.conn nmId x1]) (TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1) :=
    TcpLayerTopRecoverable.hostReads_snoc hreads hm.in_names hcs_eq x1 hhost_le rfl
      (tagOk_none inc.pair (.wire (.closed t .timeWaitDone)) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun _ => nextStart_of_closed inc t .timeWaitDone (by decide))
      (fun p hp => by rw [stateOf_end_tcbs_empty pre inc e1 _ hend1] at hp; cases hp)
      hinc1_ok hre1
  have hhost_le1 : ∀ e ∈ toHostLog l ++ [HostEv.conn nmId x1], ∀ ta, e.time = some ta → ta ≤ t := by
    intro e he ta hta
    rw [List.mem_append, List.mem_singleton] at he
    rcases he with h0 | rfl
    · exact hhost_le e h0 ta hta
    · simp [x1, e1, HostEv.time, Ev.time, Entry.time, Event.time] at hta; omega
  have hre2 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [inc2]) :=
    incReopens_extendLast_closeAbort hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
      (by show TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1 nmId = pre ++ [inc1]; simp [TcpLayerTopRecoverable.csSnoc, inc1])
      hhost_le1 rfl
      (fun _ _ h => by dsimp [e2] at h; cases h)
      (fun _ h => by dsimp [e2] at h; cases h)
      (by rw [hinc2_proto, hinc1_proto]) hinc2_ok
  have hR2_raw : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      ((toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2]) cs' :=
    TcpLayerTopRecoverable.hostReads_snoc hR1
      (by rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hm.in_names)
      (by show TcpLayerTopRecoverable.csSnoc cs nmId pre inc e1 nmId = pre ++ [inc1]; simp [TcpLayerTopRecoverable.csSnoc, inc1])
      x2 hhost_le1 rfl
      (tagOk_none inc1.pair (.report t .closedNormally) rfl rfl rfl)
      rfl rfl (fun _ _ => trivial)
      (fun _ => by
        unfold nextStart
        rw [show inc2.toConn.proto = inc2.proto from rfl, hinc2_proto,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl)
      (fun p hp => by rw [stateOf_end_tcbs_empty pre inc1 e2 _ hend2] at hp; cases hp)
      hinc2_ok hre2
  have hR2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs' := by
    rwa [hhost_eq, show toHostLog l ++ [x1, x2].map (HostEv.conn nmId) =
      (toHostLog l ++ [HostEv.conn nmId x1]) ++ [HostEv.conn nmId x2] by simp]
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
  have hlat' : (tcpHostForm config.receive_bytes key).latest (l ++ es) = t := by
    rw [TcpLayerTopCloseLog.latest_append]
    have hlat_es : (tcpHostForm config.receive_bytes key).latest es = t := by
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
  have hkept' : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es)
      (h ++ [.above (.call (.Abort nm, data, out)),
             .up (.answer (.Refused .ConnectionDoesNotExist, out))]) := by
    obtain ⟨⟨-, -, -, -, hicmp_k, -⟩, hbe, hab_k, hu, hd⟩ := hrel.kept
    refine ⟨⟨⟨cs', hR2⟩, ⟨ost, host'⟩, ⟨_, hprs'⟩, hnd_es,
      unmatchedIcmpOk_append hicmp_k (by simp [es]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_append, hbe, tookBelow_append]
      simp [tookBelow, es, tcpHostForm, HostCalls.form, CallsEv.below, HostEv.below, Tagged.below,
        x1, e1, TcpProtoSpec.Ev.below]
    · rw [List.flatMap_append, hab_k, tookAbove_append]
      simp [tookAbove, es, tcpHostForm, HostCalls.form, CallsEv.above, HostEv.above, Tagged.above,
        x1, e1, TcpProtoSpec.Ev.above, tcpReading, hnm_eq]
    · have hups : ups (h ++ [.above (.call (.Abort nm, data, out)),
            .up (.answer (.Refused .ConnectionDoesNotExist, out))]) =
          ups h ++ [.answer (.Refused .ConnectionDoesNotExist, out)] := by
        simp only [ups, List.filterMap_append]; rfl
      have hmade : (tcpHostForm config.receive_bytes key).madeUp (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeUp l ++ [.user nmId (.refused .connectionDoesNotExist)] := by
        unfold Machines.Rfc.madeUp; rw [List.flatMap_append]; rfl
      rw [hups, hmade]
      exact forall₂_append hu (.cons (Or.inr ⟨nmId, .connectionDoesNotExist, trivial, rfl⟩) .nil)
    · have hdowns : downs (h ++ [.above (.call (.Abort nm, data, out)),
            .up (.answer (.Refused .ConnectionDoesNotExist, out))]) = downs h := by
        simp only [downs, List.filterMap_append]; simp [Ev.asDown]
      have hmade : (tcpHostForm config.receive_bytes key).madeDown (l ++ es) =
          (tcpHostForm config.receive_bytes key).madeDown l := by
        unfold Machines.Rfc.madeDown; rw [List.flatMap_append]
        simp [es, tcpHostForm, HostCalls.form, CallsEv.down, HostEv.down, Tagged.down,
          x1, e1, TcpProtoSpec.Ev.down]
      rw [hdowns, hmade]; exact hd
  have hcs'_nm : cs' nmId = pre ++ [inc2] := by simp [cs', TcpLayerTopRecoverable.csSnoc, inc2]
  have hcs'_ne : ∀ n, n ≠ nmId → cs' n = cs n := fun n hn => by
    simp [cs', TcpLayerTopRecoverable.csSnoc, hn]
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
  have hwf_r1 : SlotWf laws config cs' (l ++ es) nm.row r1 := by
    refine ⟨by rw [hr1_eq]; exact hwfI.recv_ring, by rw [hr1_eq]; exact hwfI.send_ring,
      by rw [hr1_eq]; exact hwfI.recv_storage, by rw [hr1_eq]; exact hwfI.send_storage,
      by rw [hr1_eq]; exact hwfI.early_rows, by rw [hr1_eq]; exact hwfI.sacked_rows,
      by rw [hr1_eq]; exact hwfI.sack_board, by rw [hr1_eq]; exact hwfI.early_runs,
      by rw [hr1_eq]; exact hwfI.ack_delay_le, by rw [hr1_eq]; exact hwfI.challenge_le,
      by rw [hr1_eq]; exact hwfI.keep_alive_ms_ok, by rw [hr1_eq]; exact hwfI.user_timeout_ms_ok,
      by rw [hr1_eq]; exact hwfI.idle_off_iff,
      (fun _ => ⟨by rw [hr1_eq, hlive_nr]; rfl, by rw [htim1]; simp [conn.Timers.NONE],
        by rw [hr1_eq]; exact (coldMask_clear_deferred_iw r.cold_mask).1⟩),
      (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
  have hall_syns' : ∀ n ∈ names (toHostLog (l ++ es)), ∀ c ∈ cs' n,
      TcpProtoSpec.crossingSyns c.proto = false →
      (∀ s1 ∈ TcpProtoSpec.ourSyns c.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
      (∀ s1 ∈ TcpProtoSpec.peerSyns c.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns c.proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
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
        have hps : peerSyns inc2.proto = peerSyns inc.proto := by
          rw [hinc2_proto, peerSyns_snoc_nonrx _ _ (fun _ h => by cases h)]
        have hrxs2 : rxs inc2.proto = rxs inc.proto := by
          rw [hinc2_proto]; unfold rxs; rw [List.filterMap_append]; simp [Event.rx?]
        have hcr : crossingSyns inc2.proto = crossingSyns inc.proto := by
          unfold crossingSyns; rw [hos, hrxs2]
        rw [hcr] at hnc; rw [hos, hps]
        exact hrows.all_syns_ws nmId hm.in_names inc hinc_mem hnc
    · rw [hcs'_ne n hnn] at hc'; exact hrows.all_syns_ws n hn0 c hc' hnc
  have hactBack : ∀ j r' c, ActiveRowInc mem laws s' cs' (l ++ es) j r' c →
      j ≠ nm.row ∧ ActiveRowInc mem laws s cs l j r' c := by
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
  have hclk' : ClockInv mem laws config.receive_bytes key s' (l ++ es) := by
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
  have hrows' : RowsInv mem laws config key s' cs' (l ++ es) := {
    count_ok := by obtain ⟨n, hn, hle0⟩ := hrows.count_ok; exact ⟨n, by rw [show s'.rows = t_rows from rfl, hset1.1]; exact hn, hle0⟩
    gen_mono := fun j r' g hsl hnm' => by
      have hnm0 : tcpNameId { row := j, generation := g } ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hnm'
        rcases List.mem_append.mp hnm' with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hgen1]; exact hrows.gen_mono nm.row r g hslI hnm0
      · exact hrows.gen_mono j r' g hsl0 hnm0
    cold_mask_sound := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact hcm_r1
      · exact hrows.cold_mask_sound j r' hsl0
    live_no_reset := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact hrows.live_no_reset j r' hsl0 hst
    live_no_close_report := fun j r' hsl hst => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · exact absurd hst1 hst
      · exact hrows.live_no_close_report j r' hsl0 hst
    est_fin_none := fun j r' hsl established => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at established; cases established
      · exact hrows.est_fin_none j r' hsl0 established
    est_recv_fin := fun j r' hsl established => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at established; cases established
      · exact hrows.est_recv_fin j r' hsl0 established
    rx_shift_eq := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]; exact hrows.rx_shift_eq nm.row r hslI
      · exact hrows.rx_shift_eq j r' hsl0
    retrans_limits_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hr1_eq]; exact hrows.retrans_limits_wf nm.row r hslI
      · exact hrows.retrans_limits_wf j r' hsl0
    syn_una_iss_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.syn_una_iss_sync j r' hsl0 hft'
    ts_offset_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.ts_offset_sync j r' hsl0 hft'
    receive_shift_sync := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.receive_shift_sync j r' hsl0 hft'
    pre_sync_clean := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · refine ⟨(fun _ => by rw [hr1_eq]; exact (hwfI.connected hft).window_limit),
          (fun h0 => by rw [hst1] at h0; cases h0), (fun h0 => by rw [hst1] at h0; cases h0)⟩
      · exact hrows.pre_sync_clean j r' hsl0
    send_max_le_buf := fun j r' hsl hft' => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
      · rw [hst1] at hft'; exact False.elim hft'
      · exact hrows.send_max_le_buf j r' hsl0 hft'
    reopen_no_syn_data := hreop'
    all_syns_ws := hall_syns'
    listen_start_clean := hls'
    slot_wf := fun j r' hsl => by
      rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨hji, hsl0⟩
      · exact hwf_r1
      · exact slotWf_other_slot hji (fun _ _ => hne_nmId j r' hji) hcs'_ne hhost_eq
          (hne_nmId j r' hji) (hrows.slot_wf j r' hsl0)
    closed_inc_ended := fun n hn c hc' hnot => by
      have hn0 : n ∈ names (toHostLog l) := by
        rw [hhost_eq, TcpLayerTopRecoverable.names_append] at hn
        rcases List.mem_append.mp hn with h0 | h0
        · exact h0
        · simp [names] at h0; rw [h0]; exact hm.in_names
      by_cases hself : n = nmId ∧ c = inc2
      · obtain ⟨rfl, rfl⟩ := hself
        refine ⟨hend2, ⟨net, hnet, by rw [hinc2_ent]; exact htr2,
          by rw [hinc2_proto]; exact owedReplies_snoc_closed _ _ t .timeWaitDone,
          by rw [hinc2_proto]; exact pendingAbort_snoc_closed _ _ t .timeWaitDone,
          fun _ => hend2, by rw [hinc2_ent]; exact hno2,
          fun _ => Or.inr hend2, fun _ => hend2,
          fun _ _ _ _ _ => Or.inr (Or.inr hend2),
          fun _ _ _ _ _ _ _ => Or.inr hend2⟩, fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (hreop' nmId hn) (hls' nmId hn)
            (hall_syns' nmId hn inc2 hc') (fun e he ta hta => by rw [hlat']; exact hhost_le' e he ta hta) hrec' hn hc' hend2⟩
      · have hc0 : c ∈ cs n := by
          by_cases hnn : n = nmId
          · subst hnn; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · rw [hcs_eq]; exact List.mem_append_left _ hpre
            · exact absurd ⟨rfl, rfl⟩ hself
          · rwa [hcs'_ne n hnn] at hc'
        have hnot0 : ¬ ActiveRowOwns mem laws s l n c := by
          rintro ⟨j, rj, hslj, hstj, hidj, hrmij⟩
          by_cases hji : j = nm.row
          · subst hji; obtain ⟨_, _, _, h1⟩ := hslj; obtain ⟨_, _, _, h2⟩ := hslI
            rw [h1] at h2; obtain rfl := Option.some.inj (Result.ok_injective h2)
            subst hidj; rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc'
            rcases hc' with hpre | rfl
            · have he := ended_pre_of_linked none pre inc (by rw [← hcs_eq]; exact (hreads.1 nmId hm.in_names).2.1) c hpre
              rw [hrmij.not_ended] at he; cases he
            · exact hself ⟨rfl, rfl⟩
          · exact hnot ⟨j, rj, hslotFwd_ne j rj hji hslj, hstj, hidj,
              rmi_other_slot (by rw [← hidj]; exact hne_nmId j rj hji) hhost_eq hrmij⟩
        obtain ⟨hend0, hpack, _⟩ := hrows.closed_inc_ended n hn0 c hc0 hnot0
        exact ⟨hend0, hpack, fun hrec' =>
          closed_inc_ack_of_recoverable hR2 (hreop' n hn) (hls' n hn)
            (hall_syns' n hn c hc') (fun e he ta hta => by rw [hlat']; exact hhost_le' e he ta hta) hrec' hn hc' hend0⟩
    unique_tcb := fun j1 j2 r1' r2' hj12 hs1 hs2 hf1 hf2 => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rw [hst1] at hf1; cases hf1
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hst1] at hf2; cases hf2
        · exact hrows.unique_tcb j1 j2 r1' r2' hj12 hs10 hs20 hf1 hf2
    unique_listen := fun j1 j2 r1' r2' hj12 hs1 hs2 hl1 hl2 hp => by
      rcases hslotBack j1 r1' hs1 with ⟨rfl, rfl⟩ | ⟨_, hs10⟩
      · rw [hst1] at hl1; cases hl1
      · rcases hslotBack j2 r2' hs2 with ⟨rfl, rfl⟩ | ⟨_, hs20⟩
        · rw [hst1] at hl2; cases hl2
        · exact hrows.unique_listen j1 j2 r1' r2' hj12 hs10 hs20 hl1 hl2 hp
    reopen_saved_sync := fun j r' c hact hftw => by
      obtain ⟨hji, ha0⟩ := hactBack j r' c hact
      have hnid := hne_nmId j r' hji
      obtain ⟨h1, h2, sv, pre0, prev, hsv, hcs_prev, hbody, hbodySeat⟩ := hrows.reopen_saved_sync j r' c ha0 hftw
      exact ⟨h1, h2, sv, pre0, prev, hsv, by rw [hcs'_ne _ hnid]; exact hcs_prev, hbody, hbodySeat⟩ }
  have hnbdue : NotBeforeInv mem laws s' cs' (l ++ es) ∧ DueInv mem laws s' cs' (l ++ es) := by
    constructor
    · exact {
        rto_floor := fun j r' c hact hne0 => hnb.rto_floor j r' c (hactBack j r' c hact).2 hne0
        persist_floor := fun j r' c hact hne0 => hnb.persist_floor j r' c (hactBack j r' c hact).2 hne0
        persist_at_una := fun j r' c hact =>
          (hnb.persist_at_una j r' c (hactBack j r' c hact).2).clock_mono hle
        time_wait_exact := fun j r' c hact htw => hnb.time_wait_exact j r' c (hactBack j r' c hact).2 htw
        time_wait_only := fun j r' hsl hntw => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · exact ⟨by rw [htim1]; simp [conn.Timers.NONE], by rw [hr1_eq]⟩
          · exact hnb.time_wait_only j r' hsl0 hntw
        user_timeout_valid := fun j r' hsl hut_ne => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [hr1_eq] at hut_ne; exact absurd rfl hut_ne
          · exact hnb.user_timeout_valid j r' hsl0 hut_ne
        idle_positive_and_eligible := fun j r' hsl hne0 => by
          rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, hsl0⟩
          · rw [htim1] at hne0; exact absurd (by simp [conn.Timers.NONE]) hne0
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
        owed_conn_replies := fun j r' c hact ho => hdue.owed_conn_replies j r' c (hactBack j r' c hact).2 ho
        active_open_syn_due := fun j r' c hact hst hni =>
          (hdue.active_open_syn_due j r' c (hactBack j r' c hact).2 hst hni).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by change seq.FAR.val ≤ now1.val + _; omega)⟩)
        fin_queued_ready := fun j r' c hact h1 h2 h3 hfree =>
          hdue.fin_queued_ready j r' c (hactBack j r' c hact).2 h1 h2 h3 hfree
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
  have hrel' : TcpTopRel mem laws config key s' (l ++ es)
      (h ++ [.above (.call (.Abort nm, data, out)),
             .up (.answer (.Refused .ConnectionDoesNotExist, out))]) := by
    refine
      { kept := hkept'
        clock_inv := hclk'
        host_queue := hq'
        witness := ⟨cs', hR2, hrows', hnbdue.1, hnbdue.2⟩
        no_wire_close := by
          rw [hhost_eq]
          apply hrel.no_wire_close.append
          apply NoWireClose.taggedList
          intro tag member _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal)
        no_rtt_cleared := by
          rw [hhost_eq]
          apply hrel.no_rtt_cleared.append
          apply NoRttClearLog.taggedList
          intro tag member _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal)
        open_first := by
          rw [hhost_eq]
          apply hrel.open_first.append
          apply NoActiveOpen.taggedList
          intro tag member _ _ _ _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          all_goals (intro equal; cases equal) }
  have hrecs : TcpLayerTopRowsInvPlus.RecordsInv laws s cs →
      TcpLayerTopRowsInvPlus.RecordsInv laws s' cs' := by
    intro hrec
    obtain ⟨hcnt1, hrowsI⟩ := hset1
    exact TcpLayerTopRowsInvPlus.recordsInv_gone (row' := r1) hrec hcnt1
      (fun j hj => (hrowsI j).trans (ite_eq_right hj)) hslI
      ((hrowsI nm.row).trans (ite_eq_left rfl)) (by rw [hst1]; exact id) hcs'_ne
  refine ⟨(.Refused .ConnectionDoesNotExist, out), s', es, hcall, hrel', ?_, ?_, cs', hR2, hrows', hnbdue.1, hnbdue.2, hrecs⟩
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

end main

end TcpLayerTopCloseAbort
