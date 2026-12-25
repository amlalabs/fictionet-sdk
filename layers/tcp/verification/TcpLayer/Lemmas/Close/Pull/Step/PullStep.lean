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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Pull
import TcpLayer.Lemmas.Close.Pull.Step.RelPullNothing
import TcpLayer.Lemmas.Close.Reports
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Effect.Conn.RefreshHasReport
import TcpLayer.Effect.Conn.TakeReport
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec TcpLayerTopClosePull
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseReports TcpLayerTopCloseStale

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopClosePullStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! ## `TcpTopRel` after `pull_report` hands up a report from slot `i` -/

theorem rel_pull_up_with {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    {now1 : U64} {t' tr : Rw} {i : Usize} {r : conn.Conn Bf Rn}
    {rep : conn.Report} {rs : conn.Reports}
    {tr' : fictionet_interface_streams.tcp.TcpReport}
    (hnow : s.clock.val ≤ now1.val) (hfar : now1.val < seq.FAR.val)
    (hsk : Skimmed mem s.rows tr 0 i.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r))
    (hpend : r.reports.pending = true)
    (htake : conn.Conn.take_report mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok (some rep, { r with reports := rs }))
    (hct : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tr)
    (hrows' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr j)
    (htr : tcp_report_of rep = ok tr')
    (hsro : s.reports_owed = true)
    (tEv : Nat) (htEv : tEv = now1.val)
    (hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ tEv) :
    let rr : fictionet_interface_streams.tcp.TcpRowReport :=
      { «name» := { row := i, generation := r.generation }, report := tr' }
    let post := { s with clock := now1, rows := t', reports_owed := s.reports_owed }
    let events := l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)]
    ∃ prs prs', pendingReports l = some prs ∧ NoDupSlot prs ∧
      removeReport (tcpNameId rr.name) (tcpReportOf rr.report) prs = some prs' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu post events (h ++ [.up (.record (.Report rr))]) ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog events) cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu post cs events ∧
      NotBeforeInv deviceMtu mem laws post cs events ∧ DueInv deviceMtu mem laws post cs events ∧
      TcpLayerTopTimersTickFrame.SlotUpdate mem { s with clock := now1 } post i { r with reports := rs } := by
  let rr : fictionet_interface_streams.tcp.TcpRowReport :=
    { «name» := { row := i, generation := r.generation }, report := tr' }
  let s' : Tcp M Bf Rn Rw Ow :=
    { s with clock := now1, rows := t', reports_owed := s.reports_owed }
  let l' : List (CallsEv Msg) :=
    l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)]
  have hcountEq : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows := hct.trans hsk.1
  have htrEq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := skimmed_rows_eq hrel hsk
  have hrowEq : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j := fun j => by
    show mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j = _
    rw [hrows' j, htrEq j]
  obtain ⟨hen, hlist, hnotmem, hpendRs⟩ := take_report_pending
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    r rep rs tr' hpend htake htr
  obtain ⟨prs, hprs, hpnd, hp1, hp2⟩ := hrel.host_queue.pending_reports_match
  have hndSlot : NoDupSlot prs := noDupSlot_of_pending_match hpnd hp2
  have hslI : SlotSome mem s i r := slot_of_row hrel hrow
  have hmemPrs : (tcpNameId rr.name, tcpReportOf rr.report) ∈ prs := by
    rw [hp2]
    exact ⟨i, r, hslI, rfl, by rw [hlist]; exact List.mem_cons_self⟩
  obtain ⟨prs', hrem, -⟩ := removeReport_of_mem hmemPrs
  obtain ⟨hpnd', hprs'Mem⟩ := removeReport_nodup hpnd hrem
  refine ⟨prs, prs', hprs, hndSlot, hrem, ?_⟩
  have update : TcpLayerTopTimersTickFrame.SlotUpdate mem { s with clock := now1 }
      s' i { r with reports := rs } :=
    { clock := rfl
      owed := rfl
      owed_start := rfl
      owed_len := rfl
      key_eq := rfl
      turn := rfl
      deferred_mask := rfl
      deferred_at := rfl
      count := hcountEq
      other := fun j other => by rw [hrowEq, ite_eq_right other]
      at_row := by rw [hrowEq, ite_eq_left rfl] }
  have slotCases := TcpLayerTopTimersTickFrame.slot_cases update hslI
  have hslotBack : ∀ j r', SlotSome mem s' j r' →
      (j = i ∧ r' = { r with reports := rs }) ∨ (j ≠ i ∧ SlotSome mem s j r') :=
    fun j r' present => (slotCases j r').mp present
  have hslotFwd : ∀ j r0, SlotSome mem s j r0 →
      (j = i ∧ r0 = r ∧ SlotSome mem s' i { r with reports := rs }) ∨
      (j ≠ i ∧ SlotSome mem s' j r0) := by
    intro j r0 present
    by_cases same : j = i
    · subst j
      obtain ⟨_, _, _, rowRead⟩ := present
      exact Or.inl ⟨rfl, Option.some.inj (Result.ok_injective (rowRead.symm.trans hrow)),
        (slotCases i _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨same, (slotCases j r0).mpr (Or.inr ⟨same, present⟩)⟩
  have hhost : toHostLog l' = toHostLog l := by rw [toHostLog_append]; simp [toHostLog]
  have howed : owedState l' = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hpendL' : pendingReports l' = some prs' := by
    unfold pendingReports at hprs ⊢
    rw [pendingReportsFrom_append, hprs]
    simp [pendingReportsFrom, reportsStep, hrem]
  have hlatEq : s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l' := by
    show now1.val = _
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    have h1 := hrel.clock_inv.clock_eq
    change now1.val = max ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) tEv
    omega
  have hk := kept_pullReport config.receive_bytes key hprs rr hrem hlt hrel.kept
  have hsub : ∀ t0 n0, CallsEv.deferred t0 n0 ∈ l → CallsEv.deferred t0 n0 ∈ l' :=
    fun _ _ hx => List.mem_append_left _ hx
  have hrecBack : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l'
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l') →
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) := by
    intro hrec
    have hle' : tEv ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l' := by
      rw [TcpLayerTopCloseLog.latest_append, latest_single]; exact Nat.le_max_right _ _
    exact recoverable_drop_pullReport config.receive_bytes key hlt hle' hrec
  have hc := hrel.clock_inv
  have hq := hrel.host_queue
  have hactBack : ∀ j r' inc, ActiveRowInc deviceMtu mem laws s' cs l' j r' inc →
      (j = i ∧ r' = { r with reports := rs } ∧ ActiveRowInc deviceMtu mem laws s cs l i r inc) ∨
      (j ≠ i ∧ ActiveRowInc deviceMtu mem laws s cs l j r' inc) := by
    rintro j r' inc ⟨hsl, hst, hlast, hm⟩
    rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨hne, hsl0⟩
    · subst j; subst r'
      have hm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r) r inc :=
        rmi_reports (r := { r with reports := rs }) (rs := r.reports) hen.symm hm hhost.symm
      exact Or.inl ⟨rfl, rfl, hslI, hst, hlast, hm0⟩
    · exact Or.inr ⟨hne, hsl0, hst, hlast, rmi_now hm hhost.symm r'.now (Nat.le_refl _)⟩
  suffices assembled : ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l' ∧
      HostQueueInv mem laws s' l' ∧ RowsInv mem laws config key cookieKey deviceMtu s' cs l' ∧
      NotBeforeInv deviceMtu mem laws s' cs l' ∧ DueInv deviceMtu mem laws s' cs l' by
    obtain ⟨clock, queue, rows, notBefore, due⟩ := assembled
    have reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l') cs (tcpCookieTags cookieKey) := by rw [hhost]; exact hreads
    exact ⟨{ kept := hk
             clock_inv := clock
             host_queue := queue
             witness := ⟨cs, reads, rows, notBefore, due⟩
             only_logged := hhost.symm ▸ hrel.only_logged
             opened := hhost.symm ▸ hrel.opened },
      reads, rows, notBefore, due, update⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hc.frame [.log, .clock, .rows] ?_ ?_
    · clock_same
    · clock_rest
      case clock_lt_far => exact hfar
      case non_decreasing => exact hk.allowed.2.2.2.1
      case clock_eq => exact hlatEq
      case host_time_le =>
        rw [hhost]; intro e he ta ht
        exact Nat.le_trans (hc.host_time_le e he ta ht) hnow
      case row_now_le =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
        · subst j; subst r'; exact Nat.le_trans (hc.row_now_le i r hslI) hnow
        · exact Nat.le_trans (hc.row_now_le j r' hsl0) hnow
      case row_ecn_hold_clock =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact (hc.row_ecn_hold_clock _ r hslI).clock_mono hnow
        · exact (hc.row_ecn_hold_clock j r' previous).clock_mono hnow
      case row_fresh_isn =>
        intro j r' hsl
        rcases hslotBack j r' hsl with ⟨rfl, rfl⟩ | ⟨_, previous⟩
        · exact (hc.row_fresh_isn _ r hslI).clock_mono hnow
        · exact (hc.row_fresh_isn j r' previous).clock_mono hnow
  · obtain ⟨ost, ho', hlen, hk1, hnd, hab1, hab2⟩ := hq.owed_match
    refine
      { owed_match := ⟨ost, by rw [howed]; exact ho', hlen, hk1, hnd,
          fun nm entry hm => by
            obtain ⟨j, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl, hid, hre, hm'⟩ := hab1 nm entry hm
            rcases hslotFwd j r0 hsl with ⟨hji, hr0, hsl'⟩ | ⟨-, hsl'⟩
            · subst j; subst r0
              exact ⟨i, { r with reports := rs }, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl', hid, hre, hm'⟩
            · exact ⟨j, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hsl', hid, hre, hm'⟩,
          fun j r' ends seqNo tos hop ts_p ts_v ts_e hsl hre => by
            rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
            · subst j; subst r'; exact hab2 i r ends seqNo tos hop ts_p ts_v ts_e hslI hre
            · exact hab2 j r' ends seqNo tos hop ts_p ts_v ts_e hsl0 hre⟩
        deferred_rows_sync := fun ⟨j, r', hsl, hst, hcold⟩ => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hq.deferred_rows_sync ⟨i, r, hslI, hst, hcold⟩
          · exact hq.deferred_rows_sync ⟨j, r', hsl0, hst, hcold⟩
        deferred_row_logged := fun j r' hsl hst hcold => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hsub _ _ (hq.deferred_row_logged i r hslI hst hcold)
          · exact hsub _ _ (hq.deferred_row_logged j r' hsl0 hst hcold)
        deferred_tw_live := fun j r' hsl hst hcold => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact (hq.deferred_tw_live i r hslI hst hcold)
          · deferred_tw (hq.deferred_tw_live j r' hsl0 hst hcold)
        deferred_owed_imp := hq.deferred_owed_imp
        deferred_mask_bits := hq.deferred_mask_bits
        deferred_at_far := hq.deferred_at_far
        reports_owed_sound := fun hfalse => by rw [hsro] at hfalse; cases hfalse
        advice_owed_sound := fun hf j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hq.advice_owed_sound hf i r hslI
          · exact hq.advice_owed_sound hf j r' hsl0
        pending_reports_match := ⟨prs', hpendL', hpnd', ?_, ?_⟩ }
    · intro j r' hsl
      rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
      · subst j; subst r'; exact hpendRs
      · exact hp1 j r' hsl0
    · intro nm rep0
      rw [hprs'Mem (nm, rep0), hp2]
      constructor
      · rintro ⟨⟨j, r0, hsl, hid, hin⟩, hne⟩
        rcases hslotFwd j r0 hsl with ⟨hji, hr0, hsl'⟩ | ⟨-, hsl'⟩
        · subst j; subst r0
          refine ⟨i, { r with reports := rs }, hsl', hid, ?_⟩
          rw [hlist, List.mem_cons] at hin
          rcases hin with rfl | hin
          · exact absurd (show (nm, tcpReportOf tr') = (tcpNameId rr.name, tcpReportOf rr.report)
              from Prod.ext hid.symm rfl) hne
          · exact hin
        · exact ⟨j, r0, hsl', hid, hin⟩
      · rintro ⟨j, r', hsl, hid, hin⟩
        rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨hji, hsl0⟩
        · subst j; subst r'
          refine ⟨⟨i, r, hslI, hid, by rw [hlist]; exact List.mem_cons_of_mem _ hin⟩, ?_⟩
          intro heq
          obtain ⟨-, hrep⟩ := Prod.mk.inj heq
          subst hrep
          exact hnotmem hin
        · refine ⟨⟨j, r', hsl0, hid, hin⟩, ?_⟩
          intro heq
          obtain ⟨hnm, -⟩ := Prod.mk.inj heq
          have hname := tcpNameId_inj (hid.trans hnm)
          exact hji (congrArg fictionet_interface_streams.tcp.TcpName.row hname)
  · refine
      hrows.keep_of_host_append (s' := s') (l' := l') (suffix := [])
        (fun _ present => by rwa [hhost] at present)
      { count_ok := by
          obtain ⟨n, hn, hle⟩ := hrows.count_ok
          exact ⟨n, hcountEq.trans hn, hle⟩
        rows := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'
            exact
              { (hrows.rows i r hslI) with
                live_no_close_report := fun hst => by
                    have hcl0 := hrows.live_no_close_report i r hslI hst
                    have run := (conn.Conn.take_report_effect _ _ _ _ _ _ _).mp htake
                    show rs.close = conn.CloseReport.None
                    generalize hafter : ({ r with reports := rs } : conn.Conn Bf Rn) = after at run
                    rw [show rs = after.reports by rw [← hafter]]
                    cases run with
                    | r1BeforeAbort next | close next =>
                      cases hu : r.reports.urgent <;> cases hi : r.reports.icmp.active <;>
                        cases hr : r.reports.r1 <;> by_cases ha : 0 < r.reports.abandoned.val <;>
                        simp [reportNext, hpend, hcl0, hu, hi, hr, ha] at next
                    | urgent next refresh | icmp next refresh | r1 next refresh
                    | abandoned next refresh =>
                      rw [conn.Conn.refresh_has_report_eq] at refresh
                      simp only [hcl0, Std.bind_ok, Result.ok.injEq] at refresh
                      rw [← refresh] }
          · exact hrows.rows j r' hsl0
        reopen_no_syn_data := by rw [hhost]; exact hrows.reopen_no_syn_data
        all_syns_ws := by rw [hhost]; exact hrows.all_syns_ws
        listen_start_clean := by rw [hhost]; exact hrows.listen_start_clean
        slot_wf := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact slotWf_reports hen (hrows.slot_wf i r hslI) hhost
          · exact slotWf_now laws config (hrows.slot_wf j r' hsl0) hhost (Nat.le_refl _)
        closed_inc_ended := fun nm hnm inc hinc hnot => by
          rw [hhost] at hnm
          apply TcpLayerTopTimersTickLogParts.closedIncOk_append hrecBack
          apply hrows.closed_inc_ended nm hnm inc hinc
          rintro ⟨j, r0, hsl, hst, hid, hm⟩
          rcases hslotFwd j r0 hsl with ⟨hji, hr0, hsl'⟩ | ⟨-, hsl'⟩
          · subst j; subst r0
            exact hnot ⟨i, { r with reports := rs }, hsl', hst, hid,
              rmi_reports hen hm hhost⟩
          · exact hnot ⟨j, r0, hsl', hst, hid, rmi_now hm hhost r0.now (Nat.le_refl _)⟩
        unique_tcb := fun j k r1 r2 hjk hs1 hs2 hf1 hf2 => by
          rcases hslotBack j r1 hs1 with ⟨hji, hr1⟩ | ⟨-, hs10⟩ <;>
          rcases hslotBack k r2 hs2 with ⟨hki, hr2⟩ | ⟨-, hs20⟩
          · subst j; subst k; exact absurd rfl hjk
          · subst j; subst r1; exact hrows.unique_tcb i k r r2 hjk hslI hs20 hf1 hf2
          · subst k; subst r2; exact hrows.unique_tcb j i r1 r hjk hs10 hslI hf1 hf2
          · exact hrows.unique_tcb j k r1 r2 hjk hs10 hs20 hf1 hf2
        reopen_saved_sync := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hrows.reopen_saved_sync i r inc ha0
          · exact hrows.reopen_saved_sync j r' inc ha0 }
        (fun j row inc active => by
          rcases hactBack j row inc active with changed | unchanged
          · obtain ⟨sameSlot, sameRow, old⟩ := changed
            subst j; subst row
            exact ⟨r, old, rfl, rfl⟩
          · obtain ⟨_, old⟩ := unchanged
            exact ⟨row, old, rfl, rfl⟩)
        (by simpa only [List.append_nil] using hhost)
        (fun _ _ _ absent => nomatch absent)
  · refine
      { rto_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hnb.rto_floor i r inc ha0
          · exact hnb.rto_floor j r' inc ha0
        persist_floor := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hnb.persist_floor i r inc ha0
          · exact hnb.persist_floor j r' inc ha0
        persist_at_una := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact (hnb.persist_at_una i r inc ha0).clock_mono hnow
          · exact (hnb.persist_at_una j r' inc ha0).clock_mono hnow
        time_wait_exact := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hnb.time_wait_exact i r inc ha0
          · exact hnb.time_wait_exact j r' inc ha0
        time_wait_only := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.time_wait_only i r hslI
          · exact hnb.time_wait_only j r' hsl0
        user_timeout_valid := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.user_timeout_valid i r hslI
          · exact hnb.user_timeout_valid j r' hsl0
        idle_positive_and_eligible := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.idle_positive_and_eligible i r hslI
          · exact hnb.idle_positive_and_eligible j r' hsl0
        idle_deadlines_exact := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.idle_deadlines_exact i r hslI
          · exact hnb.idle_deadlines_exact j r' hsl0
        rtt_min_floor := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.rtt_min_floor i r hslI
          · exact hnb.rtt_min_floor j r' hsl0
        timers_wake_eq := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hnb.timers_wake_eq i r hslI
          · exact hnb.timers_wake_eq j r' hsl0 }
  · refine
      { owed_conn_replies := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'
            intro hne
            exact owedHeld_frame (hdue.owed_conn_replies i r inc ha0 hne) id hnow
              rfl rfl rfl rfl rfl rfl rfl rfl rfl
          · intro hne
            exact owedHeld_mono (hdue.owed_conn_replies j r' inc ha0 hne) hnow
        active_open_syn_due := fun j r' inc ha hss hnx => by
          have h0 : RowReadyOrDeferred r' ∨ (r'.send.una.val < r'.send.max.val ∧
              (r'.timers.retransmit ≠ seq.FAR ∨
                seq.FAR.val ≤ s.clock.val + max 1000 r'.rtt.rto.val)) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.active_open_syn_due i r inc ha0 hss hnx
            · exact hdue.active_open_syn_due j r' inc ha0 hss hnx
          exact (h0).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => Nat.le_trans h3 (Nat.add_le_add_right hnow _))⟩)
        ack_deadline_armed := fun j r' inc idx rx ha hrx hneed hnot => by
          have h4' : r'.state ≠ .Closed ∧ r'.state ≠ .Listen ∧ r'.state ≠ .SynSent ∧
              ((r'.ack_owed = true ∧ r'.owes = true) ∨
               (r'.ack_owed = true ∧ (r'.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧
                 (AckDeferredBelow l (slotRecordId j r') rx ∨ rx.t + TcpProtoSpec.ackDelayMs ≤ s.clock.val)) ∨
               (r'.timers.ack ≠ seq.FAR ∧ r'.timers.ack.val < rx.t + TcpProtoSpec.ackDelayMs)) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.ack_deadline_armed i r inc idx rx ha0 hrx hneed hnot
            · exact hdue.ack_deadline_armed j r' inc idx rx ha0 hrx hneed hnot
          obtain ⟨h1, h2, h3, h4⟩ := h4'
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h4 | ⟨h4a, h4b, h4c⟩ | h4
          · exact Or.inl h4
          · exact Or.inr (Or.inl ⟨h4a, h4b, h4c.imp (ackDeferredBelow_mono hsub) (fun h => Nat.le_trans h hnow)⟩)
          · exact Or.inr (Or.inr h4)
        unacked_rto_armed := fun j r' inc t0 ha ht0 => by
          have h0 : r'.send.una.val < r'.send.max.val ∧
              (RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
                RtoProgressClock r' s.clock) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.unacked_rto_armed i r inc t0 ha0 ht0
            · exact hdue.unacked_rto_armed j r' inc t0 ha0 ht0
          refine ⟨h0.1, ?_⟩
          rcases h0.2 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (h2.clock_mono hnow))
        unacked_retransmit_armed := fun j r' inc ha hlt => by
          have h0 : r'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock r' s.clock ∨
              r'.state = .Listen := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.unacked_retransmit_armed i r inc ha0 hlt
            · exact hdue.unacked_retransmit_armed j r' inc ha0 hlt
          rcases h0 with h2 | h2 | h2
          · exact Or.inl h2
          · exact Or.inr (Or.inl (h2.clock_mono hnow))
          · exact Or.inr (Or.inr h2)
        zwp_armed := fun j r' inc b ha hpw hbuf => by
          have h0 :
              (r'.send.una = r'.send.next →
                RowReadyOrDeferred r' ∨ r'.timers.persist ≠ seq.FAR ∨
                  (r'.send.una.val < r'.send.max.val ∧ r'.timers.retransmit ≠ seq.FAR) ∨
                  RtoProgressClock r' s.clock) ∧
              (r'.send.una.val < r'.send.next.val →
                RowReadyOrDeferred r' ∨ r'.timers.retransmit ≠ seq.FAR ∨
                  RtoProgressClock r' s.clock) := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.zwp_armed i r inc b ha0 hpw hbuf
            · exact hdue.zwp_armed j r' inc b ha0 hpw hbuf
          refine ⟨fun he => ?_, fun he => ?_⟩
          · rcases h0.1 he with h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (h.clock_mono hnow)))
          · rcases h0.2 he with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (h.clock_mono hnow))
        window_waits := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact (hdue.window_waits i r inc ha0).of_frame id
          · exact hdue.window_waits j r' inc ha0
        fin_queued_ready := fun j r' inc ha h1 h2 h3 hfree => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact hdue.fin_queued_ready i r inc ha0 h1 h2 h3 hfree
          · exact hdue.fin_queued_ready j r' inc ha0 h1 h2 h3 hfree
        text_kept := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact (hdue.text_kept i r inc ha0).of_frame id
          · exact hdue.text_kept j r' inc ha0
        resend_kept := fun j r' inc ha => by
          rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
          · subst j; subst r'; exact (hdue.resend_kept i r inc ha0).of_frame id hnow
          · exact (hdue.resend_kept j r' inc ha0).mono hnow
        fin_queued_progress := fun j r' inc ha hf => by
          have h0 : RowReadyOrDeferred r' ∨ r'.send.una.val < r'.send.max.val ∨
              TcpLayerTopInv.QueuedOutputTimer r' s.clock := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.fin_queued_progress i r inc ha0 hf
            · exact hdue.fin_queued_progress j r' inc ha0 hf
          rcases h0 with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _))))
        unsent_progress := fun j r' inc ha hft hne hbuf huna => by
          have h0 : RowReadyOrDeferred r' ∨ TcpLayerTopInv.QueuedOutputTimer r' s.clock := by
            rcases hactBack j r' inc ha with ⟨hji, hr', ha0⟩ | ⟨-, ha0⟩
            · subst j; subst r'; exact hdue.unsent_progress i r inc ha0 hft hne hbuf huna
            · exact hdue.unsent_progress j r' inc ha0 hft hne hbuf huna
          rcases h0 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Nat.le_trans h (Nat.add_le_add_right hnow _)))
        pending_reset_tracked := fun j r' hsl => by
          rcases hslotBack j r' hsl with ⟨hji, hr'⟩ | ⟨-, hsl0⟩
          · subst j; subst r'; exact hdue.pending_reset_tracked i r hslI
          · exact hdue.pending_reset_tracked j r' hsl0
        pending_report_pullable := fun j r' inc ha hno =>
          absurd ha.2.2.2.no_pending_obl hno }

theorem rel_pull_up {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {now1 : U64} {t' tr : Rw} {i : Usize} {r : conn.Conn Bf Rn}
    {rep : conn.Report} {rs : conn.Reports}
    {tr' : fictionet_interface_streams.tcp.TcpReport}
    (hnow : s.clock.val ≤ now1.val) (hfar : now1.val < seq.FAR.val)
    (hsk : Skimmed mem s.rows tr 0 i.val)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r))
    (hpend : r.reports.pending = true)
    (htake : conn.Conn.take_report mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok (some rep, { r with reports := rs }))
    (hct : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t' =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count tr)
    (hrows' : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t' j =
      if j = i then ok (some { r with reports := rs })
      else mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tr j)
    (htr : tcp_report_of rep = ok tr')
    (hsro : s.reports_owed = true)
    (tEv : Nat) (htEv : tEv = now1.val)
    (hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ tEv) :
    let rr : fictionet_interface_streams.tcp.TcpRowReport :=
      { «name» := { row := i, generation := r.generation }, report := tr' }
    ∃ prs prs', pendingReports l = some prs ∧ NoDupSlot prs ∧
      removeReport (tcpNameId rr.name) (tcpReportOf rr.report) prs = some prs' ∧
      TcpTopRel mem laws config key cookieKey deviceMtu { s with clock := now1, rows := t', reports_owed := s.reports_owed }
        (l ++ [.pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)])
        (h ++ [.up (.record (.Report rr))]) := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := hrel.witness
  obtain ⟨before, after, matched, noDup, popped, next, _⟩ :=
    rel_pull_up_with hrel reads rows notBefore due hnow hfar hsk hrow hpend htake hct hrows' htr
      hsro tEv htEv hlt
  exact ⟨before, after, matched, noDup, popped, next⟩

theorem pull_core {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  dsimp only
  have hspec := takes_pull_spec mem s now
  cases hro : s.reports_owed
  · rw [hro] at hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    refine ⟨.Nothing, s, [], hspec, ?_, ?_, fun hrec => by simpa using hrec⟩
    · simpa [pulled] using hrel
    · intro e he; cases he
  · obtain ⟨cs, -, hrows, -, -⟩ := hrel.witness
    obtain ⟨count, hcount, -⟩ := hrows.count_ok
    let now1 : U64 := if s.clock.val < (TcpLayerStepClock.clockAt now).val then TcpLayerStepClock.clockAt now else s.clock
    have hnow1Val : now1.val = max s.clock.val (callTime now) := by
      have := TcpLayerStepClock.clockAt_val now
      dsimp only [now1]; split <;> omega
    have hnow1Clk : now1.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hnow1Val, hrel.clock_inv.clock_eq]
      change max ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l) (callTime now) =
        max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
      omega
    have hnowLe : s.clock.val ≤ now1.val := by omega
    have hfar : now1.val < seq.FAR.val := by rw [hnow1Clk]; exact hrel.clock_inv.call_lt_far now
    have hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ now1.val := by
      rw [← hrel.clock_inv.clock_eq]; exact hnowLe
    have hs1 : (if s.clock.val < (TcpLayerStepClock.clockAt now).val then { s with clock := TcpLayerStepClock.clockAt now } else s) =
        { s with clock := now1 } := by
      dsimp only [now1]; split <;> rfl
    rw [hs1] at hspec
    have hif : (if s.reports_owed = true then Tcp.pull_report mem { s with clock := now1 }
        else ok (.Nothing, s)) = Tcp.pull_report mem { s with clock := now1 } := by
      rw [hro]; rfl
    rw [hif] at hspec
    obtain ⟨p, t', b', hpr, hout⟩ := pull_report_spec mem laws.rows { s with clock := now1 } count hcount
    rw [hpr] at hspec
    rcases hout with ⟨rfl, rfl, hsk⟩ |
      ⟨i, r0, rep, rs, tr, -, -, hsk, hrow, hpend, -, htake, hct, hrows', rfl, tr', htr, rfl⟩
    · -- Nothing left: clear `reports_owed`, log `clockTick`
      refine ⟨.Nothing, { s with clock := now1, rows := t', reports_owed := false },
        [.clockTick ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)],
        hspec, ?_, ?_, ?_⟩
      · simpa [pulled] using
          rel_pull_nothing hrel hnowLe hfar hcount hsk _ hnow1Clk.symm (hnow1Clk ▸ hlt)
      · intro e he t' ht'
        rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact onTime_neutral config.receive_bytes key (neutral_clockTick _) rfl (hnow1Clk ▸ hlt)
    · -- Report found on row `i`: hand up and log `pullReport`
      let rr : fictionet_interface_streams.tcp.TcpRowReport :=
        { «name» := { row := i, generation := r0.generation }, report := tr' }
      obtain ⟨prs, prs', hprs, hndSlot, hrem, hrel'⟩ :=
        rel_pull_up hrel hnowLe hfar hsk hrow hpend htake hct hrows' htr hro
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) hnow1Clk.symm (hnow1Clk ▸ hlt)
      refine ⟨.Up (.Report rr), { s with clock := now1, rows := t', reports_owed := s.reports_owed },
        [.pullReport ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
          (tcpNameId rr.name) (tcpReportOf rr.report)],
        ?_, hrel', ?_, ?_⟩
      · simpa [hro] using hspec
      · intro e he t' ht'
        rw [List.mem_singleton] at he; subst he; cases ht'; rfl
      · exact onTime_pullReport config.receive_bytes key hprs hndSlot hrem (hnow1Clk ▸ hlt)

/-- A pull that hands up a record emits a timed event, even when the log
also admits untimed local input events. -/
theorem pull_up_clock (rb : Usize) (key : Std.Array U8 32#usize)
    {l es : List (CallsEv Msg)} {h : List LayerEv} {x : Ab} (now : U64)
    (before : Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (after : Kept (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ es) (h ++ [.up (.record x)]))
    (hat : (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).At
      ((tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).clock l now) es) :
    callTime now ≤ (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) := by
  have output : es.flatMap CallsEv.up ≠ [] := by
    intro empty
    have longer := after.up.length_eq
    have earlier := before.up.length_eq
    change (ups (h ++ pulled (.Up x))).length =
      ((l ++ es).flatMap CallsEv.up).length at longer
    change (ups h).length = (l.flatMap CallsEv.up).length at earlier
    rw [List.flatMap_append, empty, List.append_nil, ← earlier] at longer
    simp [pulled, ups, List.filterMap_append, Ev.asUp] at longer
  obtain ⟨event, member, handedUp⟩ : ∃ e ∈ es, CallsEv.up e ≠ [] := by
    by_contra! silent
    exact output (List.flatMap_eq_nil_iff.mpr silent)
  have timed : ∃ t, event.time = some t := by
    cases event with
    | host hev =>
      cases hev with
      | conn _ tx =>
        cases hx : tx.ev with
        | entry e | rebuilt e => exact ⟨e.time, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
        | dropped t _ _ => exact ⟨t, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
        | reset t _ _ => exact ⟨t, by simp [CallsEv.time, HostEv.time, Ev.time, hx]⟩
      | _ => exact ⟨_, rfl⟩
    | resolution _ => exact (handedUp rfl).elim
    | _ => exact ⟨_, rfl⟩
  obtain ⟨atTime, timeEq⟩ := timed
  have atClock := hat event member atTime timeEq
  have beforeLatest := time_le_latest (cookieKey := cookieKey) (deviceMtu := deviceMtu)
    rb key (l ++ es) event (List.mem_append_right _ member) atTime timeEq
  rw [atClock] at beforeLatest
  exact Nat.le_trans (Nat.le_max_left (callTime now) _) beforeLatest

/-- **Phase 3, Field 1 (`pull_step`)**: complete `Takes.pull` + `Takes.refused`
proof for `MeetsRfc.pull`, over all valid configs,
arenas, memory, and keys. -/
theorem pull_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey deviceMtu
    ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, (fun _ _ => True) why x → ∃ s'' es', m.refused s' now why = ok s'' ∧
        Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨p, s', es, hpull, hrel', hat, hot⟩ := pull_core now hrel
  refine ⟨p, s', es, hpull, hrel', hat, hot, ?_⟩
  intro x hp why _
  subst hp
  let t' := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock (l ++ es) now
  have hlt : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) ≤ t' := Nat.le_max_right _ _
  have hne := neutral_upperRefusal t'
  have hh := toHostLog_neutral hne (l ++ es) []
  have ho := owedState_neutral hne (l ++ es) []
  have hp' := pendingReports_neutral hne (l ++ es) []
  simp only [List.append_nil] at hh ho hp'
  have hclk_eq : s'.clock.val =
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es ++ [.upperRefusal t']) := by
    have hnow_le := pull_up_clock config.receive_bytes key now hrel.kept
      (by simpa only [pulled] using hrel'.kept) hat
    have ht'_eq : t' = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es) := by
      dsimp only [t', Machines.Rfc.clock]; omega
    rw [TcpLayerTopCloseLog.latest_append _ _ (l ++ es) [.upperRefusal t'], latest_single]
    change s'.clock.val = max ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ es)) t'
    rw [hrel'.clock_inv.clock_eq, ht'_eq]; clock_max
  have hk' : Kept (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading
      (l ++ es ++ [.upperRefusal t']) (h ++ [.up (.record x), .above (.refusal why)]) := by
    have h1 := kept_upperRefusal config.receive_bytes key why hlt hrel'.kept
    simpa [pulled, List.append_assoc] using h1
  refine ⟨s', [.upperRefusal t'], rfl, ?_, ?_, ?_⟩
  · exact frame laws config hrel' (step_refl hrel')
      ⟨hh, ho, hp', fun _ _ hx => List.mem_append_left _ hx, hk'.allowed.2.2.2.1, by arrivals_kept⟩
      hclk_eq hrel'.clock_inv.clock_lt_far hk'
  · intro e he t0 ht0
    rw [List.mem_singleton] at he; subst he; cases ht0; rfl
  · exact onTime_neutral config.receive_bytes key hne rfl hlt

end TcpLayerTopClosePullStep

#print axioms TcpLayerTopClosePullStep.pull_core
#print axioms TcpLayerTopClosePullStep.pull_step
