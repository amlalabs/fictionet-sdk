import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Helpers.OnTimeOfCloseAbortStep
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.Send.Endpoint.EndpointTraceUntimedAndNoPendingSnocSent
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Generation.Emit
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Effect.Cookie.SentAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows TcpLayerTopFrameHostDue
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock_result_same write_chosen_row_spec)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersBurstSent (SentCursor sent_cursor sent_retransmit_timer sent_starts_wire_retry
  sent_keeps_armed_retry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

variable {cookieKey : Option TcpCookieKey}

section HostBurstAndAssembly

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- Factored per-row semantic and frame obligations for `timer_row_emit` over bare `TcpTopRel`:
* `valid_sent`: `ValidTraceUntimed` for `inc.proto ++ [.sent tx]` (`SendOk`, port/timestamp/ISN);
* `sent_obl`: `SentEndpointObl` for `Entry.sent tx more` (around
  `rtoZwp` / side-record `RowRecovery`/`RowPathCong`/`RowSackCong`);
* `syn_ack_ts`: passive `<SYN,ACK>` timestamp option consistency when `tx.seg.isSynAck`;
* `aux` & `aux_ok`: optional post-send `TimerAuxEntry` burst (e.g. `sent_idle_restart`
  `.congestion` and `.cwndReduced`) with `AuxTraceChainOk` and non-report/non-deferred tags;
* `kept_obs` & `touched_holds`: `TcpLayerTopFrame.rowMatchesInc_frame` delta obligations on
  `emitChangedParts` (zero 61-field constructors; isolates `DeferredStallSync` on
  `Fld.retrans_sync` when `old.retrans.first_handoff = .Deferred`);
* `changed_rows`, `changed_nb`, `changed_due`: single-slot frame clauses for `rowsInv_after`,
  `notBefore_after`, and `due_after`. -/
structure RowEmitInputs
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop where
  step_of_prepared :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment},
      let nm := slotRecordId at_ row
      let net := rowNet row.ends.network
      let t := s'.clock.val
      let more := rowSendMore row inc.pair
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s' cs l →
      NotBeforeInv mem laws s' cs l →
      DueInv mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      SentCorePreserved row row' →
      cs nm = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      (∃ h, TcpLayerTopInv.TcpTopRel mem laws config key cookieKey s' l h) →
      (∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
        (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s')) →
      s'.prepared = .Row at_ →
      ∃ (loc : SendLocal) (aux : List TimerAuxEntry) (keptObs : List Obs),
        let tx : Tx :=
          { t := t
            seg := seg
            bytes := tcpOcts out'.val
            ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
            dontFragment := true
            loc := loc
            isnChosenAt := emitIsnChosenAt row seg }
        let evs := emitCallsEvs nm inc.pair t tx more aux
        let sfx : List (Ev Msg) :=
          .entry (.sent tx more) :: aux.map (fun k => .entry (k.toEntry t))
        let inc2 := Inc.appendOwn inc sfx
        let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
        tx.seg.header.srcPort = inc.pair.localSocket.port ∧
        tx.seg.header.dstPort = inc.pair.remoteSocket.port ∧
        tx.seg.header.flags.rst = false ∧
        (∀ k ∈ aux, (∃ c, k = .congestion c) ∨ k = .cwndReduced) ∧
        ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
          (proj (entries inc.log ++ [Entry.sent tx more])) ∧
        SentEndpointObl net (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
          inc.agreed (entries inc.log) tx more
          (hostHandedOff (toHostLog l) cs nm inc || inc.start.isReopened) ∧
        (tx.seg.isSynAck = true → !(ourSyns inc.proto).any (·.isInitialSyn) = true →
          ∀ syn, peerInitialSyn inc.proto = some syn →
            (!tx.seg.tsValues.isEmpty) =
              (match (txs inc.proto).find? (fun u => u.seg.isSynAck) with
               | some first => !first.seg.tsValues.isEmpty
               | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
                   !syn.tsValues.isEmpty)) ∧
        AuxTraceChainOk (tcpLocalConfigOf config.receive_bytes) key net tcpEndpointConfig
          inc.agreed (entries inc.log ++ [Entry.sent tx more]) t aux ∧
        IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc2]) ∧
        (∀ o ∈ keptObs, o.Kept nm l inc (l ++ evs) sfx) ∧
        (∀ f : Fld, f.Touched emitChangedParts keptObs = true →
          f.holds (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2) ∧
        (RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ evs) nm row' inc2 →
          ChangedRows mem laws config key cookieKey s'' cs' (l ++ evs) at_ row' inc2 ∧
          ChangedNotBefore mem laws s'' cs' (l ++ evs) at_ row' inc2 ∧
          ChangedDue mem laws s'' cs' (l ++ evs) at_ row' inc2)

variable {M Bf Rn Rw Ow : Type}

/-- Top-level `timerRowEmit` discharge (`TcpLayerTopAssemblyDischarges:677-690`), proved from
the concrete `prepare` + `emit` execution, wire segment decoding, frame theorems
(`rowMatchesInc_frame`, `rowsInv_after`, `notBefore_after`, `due_after`), and `RowEmitInputs`. -/
theorem timer_row_emit
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (inputs : RowEmitInputs mem laws config key cookieKey)
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (out : Slice U8) (hout : out.length = hd.len.val) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
      TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨row0, hslot0, ready0, hfinOk0, hspan0, _, heff_eq, hrow_now0, _⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  obtain ⟨s'', out', row, row', hemit, hout'_len, hslot, hslot'', hcnt_eq, hother_eq,
    hwr, hsent, hcore, hs''_clk, hs''_key, hs''_owed, hs''_os, hs''_ol, hs''_dm, hs''_da,
    hs''_ro, hs''_ao, _, hs''_ck, hs''_turn⟩ :=
    emit_row_exec_spec now hd at_ out rel prep selected rel' hout
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨_, _, _, hr_at⟩ := hslot
  have ⟨_, _, _, hr''_at⟩ := hslot''
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := rel'.witness
  set nm := slotRecordId at_ row
  -- Extract active incarnation `inc` for `(at_, row)` from `RowsInv.slot_wf`.
  have hwf_ft := (hRows.slot_wf at_ row hslot).connected ready0.live
  obtain ⟨inc, hlast_inc, hrm0, _⟩ := hwf_ft.matched
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq ready0.live
  -- Decode the emitted wire segment and verify `tcpReading.down`.
  obtain ⟨seg, hencs, _, hseq, hack, hdlen, hsyn, hfin, hrd_down⟩ :=
    emit_row_wire_spec now hd at_ row inc.pair out out' rel prep selected rel' hslot
      hpair_eq hout'_len hwr
  -- Instantiate `RowEmitInputs`.
  obtain ⟨loc, aux, keptObs, hsrcPort, hdstPort, hno_rst, haux_kinds, hvu_sent, hsent_obl,
    hsyn_ack_ts, haux_chain, hreopens, hkept_obs, htouched, hpost_clauses⟩ :=
    inputs.step_of_prepared hR hRows hNB hDue hslot hslot'' hcnt_eq hother_eq hs''_clk
      hs''_ro hs''_ao ready0 hfinOk0 hspan0 hrow_now0 hwr hsent hcore hcs_nm hrm0
      hencs hseq hack hdlen hsyn hfin ⟨_, rel'⟩ ⟨_, _, prep⟩ selected
  set t := s'.clock.val
  set more := rowSendMore row inc.pair
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := loc
      isnChosenAt := emitIsnChosenAt row seg }
  set evs := emitCallsEvs nm inc.pair t tx more aux
  set sfx : List (Ev Msg) := .entry (.sent tx more) :: aux.map (fun k => .entry (k.toEntry t))
  set inc2 := Inc.appendOwn inc sfx
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
  -- Prove `RowMatchesInc` via `TcpLayerTopFrame.rowMatchesInc_frame` (ZERO 61-field constructor!).
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) ((l ++ es) ++ evs) nm row' inc2 :=
    rowMatchesInc_frame hrm0 (rowBounds_of_rowsInv hRows hslot) emitChangedParts
      hcore.same_untouched keptObs hkept_obs htouched
  obtain ⟨hC_rows, hC_nb, hC_due⟩ := hpost_clauses hrm'
  -- Prove `HostReads` on `toHostLog ((l ++ es) ++ evs)` via `hostReads_append_entries`.
  have hci := rel'.clock_inv
  have hq := rel'.host_queue
  have hsfx_map : (emitTags inc.pair t tx more aux).map (·.ev) = sfx := by
    simp [emitTags, emitSentTag, emitAuxTag, sfx, List.map_map]
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet_eq : net0 = rowNet row.ends.network := by
    rw [← hpair_eq] at hnet0
    cases hn : row.ends.network <;> simp [endsToPair, tcpToAddr, network, rowNet, hn] at hnet0 ⊢ <;>
      exact hnet0.symm
  subst net0
  have hent_time : ∀ y ∈ entries inc.log, y.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le hrm0.in_names inc hinc_mem
  obtain ⟨htr_sent, hno_sent⟩ := endpointTraceUntimed_and_noPending_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened tx more htr0 hrm0.no_pending_obl hent_time
    (fun hr => by rw [hno_rst] at hr; cases hr) hrm0.not_ended hrm0.no_abort_call
    hvu_sent hsent_obl hsyn_ack_ts
    (by
      have read := hR.1 nm hrm0.in_names
      rw [hcs_nm] at read
      exact openedActively_of_initial_send hrm0 ready0.live read
        (show (init ++ [inc])[init.length]? = some inc by simp) hvu_sent)
  have ht_sent : ∀ y ∈ entries inc.log ++ [Entry.sent tx more], y.time ≤ t := by
    intro y hy
    rcases List.mem_append.mp hy with hy0 | hy1
    · exact hent_time y hy0
    · obtain rfl := List.mem_singleton.mp hy1
      exact le_refl t
  obtain ⟨htr_final, _⟩ := endpointTrace_snoc_aux_list
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) tcpEndpointConfig
    inc.agreed inc.start.isReopened t (entries inc.log ++ [Entry.sent tx more]) aux
    htr_sent hno_sent (notInRxOrLossReaction_snoc_sent _ _ _) ht_sent haux_chain
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es)) cs nm inc)
      (hostHandedOff (toHostLog (l ++ es)) cs nm inc) := by
    refine ⟨rowNet row.ends.network, hnet0, fun ev0 hev0 => ?_, ?_⟩
    · have hown_eq : inc2.own = inc.own ++ sfx := by cases inc; rfl
      rw [hown_eq, List.mem_append] at hev0
      rcases hev0 with h1 | h2
      · exact hown0 ev0 h1
      · rcases List.mem_cons.mp h2 with rfl | hm
        · trivial
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
          rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> trivial
    · rw [entries_appendOwn_emit]
      refine htr_final.cookie_eq (TcpLayerCookie.any_isRebuilt_append (own := inc.own) ?_).symm
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp m
        rfl
  let ext : List Event := Event.sent tx :: (aux.map (TimerAuxEntry.toEntry (M := Msg) t)).filterMap Entry.event?
  have hproto_ext : inc2.proto = inc.proto ++ ext := by
    show proj (entries inc2.log) = proj (entries inc.log) ++ ext
    rw [entries_appendOwn_emit, TcpLayerTopDataRfc.proj_append, TcpLayerTopDataRfc.proj_append]
    simp [proj, Entry.event?, ext, List.append_assoc]
  have ordinaryTags : ∀ x ∈ emitTags inc.pair t tx more aux, ∀ u,
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    intro x hx u
    rcases List.mem_cons.mp hx with rfl | hm
    · intro h; cases h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> intro h <;> cases h
  have ordinary : ∀ n x u, HostEv.conn n x ∈ toHostLog evs →
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    rw [toHostLog_emitCallsEvs]
    intro n x u member
    obtain ⟨tag, ht, eq⟩ := List.mem_map.mp member
    obtain ⟨_, rfl⟩ := HostEv.conn.inj eq
    exact ordinaryTags tag ht u
  have updated : cs' nm = init ++ [inc2] := by
    simp [cs', TcpLayerTopTimersTickReads.csAppend, inc2]
    rw [extendMany_eq_appendOwn]
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog (l ++ es)).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases named : n = nm
    · subst n
      rw [updated, hcs_nm]
      have ht := congrArg List.length (hR.1 nm hrm0.in_names).ownEvents
      rw [hcs_nm] at ht
      have tot : (subLog nm (toHostLog (l ++ es))).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        simpa [TcpLayerTopRecoverable.total] using ht
      apply TcpLayerTopTimersTickReads.current_key_extendMany inc sfx init
      rw [← tot]
      exact TcpLayerTopRecoverable.subLog_take_length_le nm _ i
    · simp [cs', TcpLayerTopTimersTickReads.csAppend, named]
  have contextual : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog (l ++ es) ++ toHostLog evs) cs' nm inc2)
      (hostHandedOff (toHostLog (l ++ es) ++ toHostLog evs) cs' nm inc2) := by
    refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := sfx) hcs_nm updated
      (hR.1 nm hrm0.in_names) rfl rfl rfl rfl (by cases inc; rfl) ?_
      hRows.handOffs_complete ?_ currentFrame hinc2_ok
    · intro r m
      simp only [sfx, entries, List.filterMap_cons, List.mem_cons]
      intro member
      rcases member with bad | tail
      · cases bad
      · have eqEntries : entries (aux.map (fun k => Ev.entry (Message := Msg) (k.toEntry t))) =
            aux.map (TimerAuxEntry.toEntry (M := Msg) t) := by
          suffices ∀ xs : List TimerAuxEntry,
              entries (xs.map (fun k => Ev.entry (Message := Msg) (k.toEntry t))) =
                xs.map (TimerAuxEntry.toEntry (M := Msg) t) from this aux
          intro xs
          induction xs with
          | nil => rfl
          | cons k ks ih => simp [entries, ih]
        rw [eqEntries] at tail
        obtain ⟨k, hk, eq⟩ := List.mem_map.mp tail
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> cases eq
    · intro j donor x time y outside atIndex closes next
      rw [List.getElem?_append_right outside] at atIndex
      exact (ordinary donor x time (List.mem_of_getElem? atIndex) closes).elim
  have liveBefore : row.state ≠ .Closed := by
    intro closed
    have h : HasFourTuple row.state := ready0.live
    rw [closed] at h
    exact h
  have issChange : TcpLayerTopRecoverable.HandoffIssChange (toHostLog (l ++ es)) cs nm inc inc2 := by
    intro i donor x time previous previousLog y close closed before paired selected iss after different
    have oldMissing : (sndState inc.agreed inc.proto).iss = none := by
      cases oldIssued : (sndState inc.agreed inc.proto).iss with
      | none => rfl
      | some oldIss =>
        exfalso
        have stable (more : List Event) : (sndState inc.agreed (inc.proto ++ more)).iss = some oldIss := by
          induction more using List.reverseRecOn with
          | nil => simpa using oldIssued
          | append_singleton rest event ih =>
            rw [← List.append_assoc]
            exact TcpProtoSpec.SendStream.iss_stays _ _ ih
        rw [show inc2.agreed = inc.agreed from rfl, hproto_ext, stable ext] at after
        exact different (oldIssued.trans after)
    have active : ActiveRowInc mem laws s' cs (l ++ es) at_ row inc :=
      ⟨hslot, liveBefore, by rw [hcs_nm]; simp, hrm0⟩
    obtain ⟨oldDonor, oldLog, donorRead, fromTw, floorEq⟩ :=
      hRows.handoff_isn_floor i donor x time at_ row inc y active close closed
        (List.getElem?_eq_some_iff.mp paired).1 paired selected oldMissing
    rw [before] at donorRead
    obtain ⟨rfl, rfl⟩ := Option.some.inj donorRead
    obtain ⟨state, _, seat⟩ := hRows.reopen_saved_sync at_ row inc active fromTw
    have above : lt32 (UInt32.ofNat ((row.reopen.prev_max.val - 1) % 4294967296))
        (UInt32.ofNat row.send.iss.val) = true := by
      rcases seat with ⟨due, max⟩ | lt
      · exact (ready0.syn_seated ⟨due, Or.inr state, max⟩).elim
      · exact lt
    have newFour := hcore.hasFourTuple_iff.mpr ready0.live
    have bounds := hC_rows.slot_wf.connected newFour
    have outstanding : row'.send.iss.val < row'.send.max.val := by
      by_contra! no
      have equal : row'.send.max.val = row'.send.iss.val := by
        have a := bounds.iss_le_una
        have b := bounds.una_le_next
        have c := bounds.next_le_max
        omega
      have nil := (hrm'.unsent_syn_no_syns newFour equal).1
      have none := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc2.agreed) _ nil
      rw [after] at none; cases none
    have newIss := (hrm'.snd_sync newFour outstanding).1
    rw [after, show row'.send.iss = row.send.iss from hcore.send_iss_eq] at newIss
    unfold ReopenIsnOk
    rw [← floorEq, Option.some.inj newIss]
    exact above
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ evs)) cs' (tcpCookieTags cookieKey) := by
    rw [toHostLog_append, toHostLog_emitCallsEvs]
    have htags_time : ∀ x ∈ emitTags inc.pair t tx more aux, x.ev.time = some t := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> rfl
    have htags_pair : ∀ x ∈ emitTags inc.pair t tx more aux, TagOk inc.pair x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · unfold TagOk Fits
        refine ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
          by simp [emitSentTag, Ev.openCall, OpensOk]⟩
        simp only [emitSentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
        obtain ⟨rfl, rfl, rfl⟩ := h0
        exact ⟨hsrcPort, hdstPort, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;>
          exact ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl,
            fun lp rp la h0 => by simp [emitAuxTag, TimerAuxEntry.toEntry, Ev.ends] at h0,
            by simp [emitAuxTag, TimerAuxEntry.toEntry, Ev.openCall, OpensOk]⟩
    have htags_open : ∀ x ∈ emitTags inc.pair t tx more aux, x.ev.openCall = none := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> rfl
    have htags_evok : ∀ x ∈ emitTags inc.pair t tx more aux,
        ∀ (cs₀ : Nat → List (Inc Msg)) P,
          EvOk cs₀ P (HostEv.conn nm x) (tcpLocalConfigOf config.receive_bytes key).dropListenSynFin := by
      intro x hx _ _
      rcases List.mem_cons.mp hx with rfl | hm
      · simp [EvOk, emitSentTag]
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;> simp [EvOk, emitAuxTag, TimerAuxEntry.toEntry]
    have hext_eq : TcpLayerTopTimersTickReads.extendMany inc ((emitTags inc.pair t tx more aux).map (·.ev)) = inc2 := by
      rw [hsfx_map, extendMany_eq_appendOwn]
    have hnot_ended2 : ended inc2.toConn.proto = false := hrm'.not_ended
    have hhr := TcpLayerTopTimersTickReads.hostReads_append_entries (notRebuilt := fun x hx en h => by
        simp only [emitTags, List.mem_cons, List.mem_map] at hx
        rcases hx with rfl | ⟨k, _, rfl⟩ <;> simp [emitSentTag, emitAuxTag] at h) hR hrm0.in_names hcs_nm
      (emitTags inc.pair t tx more aux) hci.host_time_le htags_time htags_pair htags_open htags_evok
      (fun hend => by rw [hext_eq, hnot_ended2] at hend; cases hend)
      (by
        intro ys _ _ p hp
        have hlen_ys : TcpLayerTopRecoverable.total init + inc.own.length + ys.length =
            TcpLayerTopRecoverable.total init +
              (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).own.length := by
          rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, Nat.add_assoc]
        rw [hlen_ys] at hp
        have hp_eq : p = inc.pair :=
          mem_stateOf_tcbs_eq_pair init (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))) _ hp
        subst p
        exact pair_mem_stateOf_tcbs_of_fourTuple init _ hrm0 ready0.live)
      hRows.handOffs_complete ordinaryTags
      (by rw [hext_eq]; exact issChange)
      (by rw [hext_eq, hsfx_map, ← toHostLog_emitCallsEvs]; exact contextual)
      (by rw [hext_eq]; exact hreopens)
    simpa only [hsfx_map] using hhr
  -- Build `SlotStep` for `(at_, row)` -> `(at_, row')`.
  obtain ⟨_, _, _, _, hevs_time, hevs_owed, hevs_prs, hevs_nwc, hevs_nrc⟩ :=
    emitCallsEvs_projections nm inc.pair t tx more aux haux_kinds rfl
  have hquiet : ∀ h0 ∈ toHostLog evs, TcpLayerTopDataGeneralProcEvs.QuietOf nm t h0 := by
    rw [toHostLog_emitCallsEvs]
    intro h0 hh0
    obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp hh0
    rcases List.mem_cons.mp htg with rfl | hm
    · exact ⟨emitSentTag inc.pair tx more, rfl, rfl, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
      rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl <;>
        exact ⟨emitAuxTag inc.pair t _, rfl, rfl, rfl⟩
  have hStep : SlotStep mem laws s' s'' cs cs' (l ++ es) evs t at_ row row' init inc inc2 :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt_eq
      other := hother_eq
      generation_eq := hcore.generation_eq
      host_generation := TcpLayerGeneration.write_chosen_generation hemit
      cs_nm := hcs_nm
      cs'_nm := by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, extendMany_eq_appendOwn, inc2]
      cs'_other := fun n hn => by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm0
      quiet := hquiet
      clk_le := by rw [hs''_clk]
      reports_owed := fun hr => by rw [hs''_ro]; exact hr }
  -- Prove `ClockInv` and `HostQueueInv` on `s''` and `(l ++ es) ++ evs`.
  have hnd' : NonDecreasing ((l ++ es) ++ evs) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hevs_time
  have hlat' : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).latest ((l ++ es) ++ evs) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hevs_time
  have hClk'' : ClockInv mem laws config.receive_bytes key cookieKey s'' ((l ++ es) ++ evs) := by
    refine hci.frame [.log, .clock, .turn, .count, .rows, .cookieSentAt] ?_ ?_
    · clock_same
      case clockLe => rw [hs''_clk]
    · clock_rest
      case clock_lt_far => rw [hs''_clk]; exact hci.clock_lt_far
      case non_decreasing => exact hnd'
      case clock_eq => rw [hs''_clk, hlat']
      case host_time_le =>
        intro e he ta hta
        rw [hs''_clk]
        rw [toHostLog_append, toHostLog_emitCallsEvs, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain ⟨tg, htg, rfl⟩ := List.mem_map.mp he
          change tg.ev.time = some ta at hta
          rcases List.mem_cons.mp htg with rfl | hm
          · have ht_eq : (emitSentTag inc.pair tx more).ev.time = some t := rfl
            rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
            rcases haux_kinds k hk with ⟨c, rfl⟩ | rfl
            · have ht_eq : (emitAuxTag inc.pair t (.congestion c)).ev.time = some t := rfl
              rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
            · have ht_eq : (emitAuxTag inc.pair t .cwndReduced).ev.time = some t := rfl
              rw [ht_eq] at hta; obtain rfl := Option.some.inj hta; exact le_refl _
      case turn_bound => exact hs''_turn
      case row_now_le =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.now_eq]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old
      case row_ecn_hold_clock =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          intro _ live held far
          have liveBefore : row.state ≠ .TimeWait := by
            intro tw
            change row.incarnation.state = .TimeWait at tw
            rcases hcore.state_step with same | ⟨oldState, _⟩ | ⟨oldState, _⟩ | ⟨oldState, _⟩
            · exact live (same.trans tw)
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
            · rw [tw] at oldState; cases oldState
          have heldBefore : row.ecn.timer_hold = true := hcore.ecn_hold_eq.symm.trans held
          obtain ⟨_, _, timer, _, _⟩ := sent_retransmit_timer _ _ _ _ s'.clock row row'
            s'.built ready0.rto_ge hsent
          rcases timer with retained | allocated
          · exact hci.row_ecn_hold_clock at_ row hslot ready0.live liveBefore heldBefore
              (retained.symm.trans far)
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cap, _⟩ :=
              (hRows.slot_wf at_ row hslot).connected ready0.live
            change row'.timers.retransmit.val =
              min (s'.clock.val + min row.rtt.rto.val seq.FAR.val) U64.max at allocated
            rw [far] at allocated
            apply rto_clock_near_max cap
            omega
        · exact hci.row_ecn_hold_clock j r0 previous
      case row_fresh_isn =>
        intro j r0 hs0
        rw [hs''_clk]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, previous⟩
        · subst j; subst r0
          obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ s'.clock row row'
            s'.built hsent
          have issMax : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := by
            have a := ((hRows.slot_wf at_ row hslot).connected ready0.live).iss_le_una
            have b := ((hRows.slot_wf at_ row hslot).connected ready0.live).una_le_next
            have c := ((hRows.slot_wf at_ row hslot).connected ready0.live).next_le_max
            change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at a
            change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at b
            change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at c
            omega
          exact TcpLayerTopTimersRowEmit.SentCorePreserved.freshIsnClock hcore
            (by rw [cursor.max_val]; exact Nat.le_max_right _ _) issMax
            (hci.row_fresh_isn at_ row hslot) (Nat.le_refl _)
        · exact hci.row_fresh_isn j r0 previous
  -- Prove `RowsInv`, `NotBeforeInv`, `DueInv` via `rowsInv_after`, `notBefore_after`, `due_after`.
  have hPairs : ChangedPairs mem s'' at_ row' :=
    changedPairs_of_fourTuple hStep hRows hcore ready0.live
  have retainedReopen : row'.state ≠ .Closed → row'.reopen.from_tw = true →
      row'.reopen.from_tw = row.reopen.from_tw := by
    intro live fromTw
    have active : ActiveRowInc mem laws s'' cs' ((l ++ es) ++ evs) at_ row' inc2 :=
      ⟨hslot'', live, by rw [TcpLayerTopFrameHost.recordId_eq hStep, updated]; simp,
        by rw [TcpLayerTopFrameHost.recordId_eq hStep]; exact hrm'⟩
    exact hcore.fresh_back (Or.inr (hC_rows.reopen_saved_sync active fromTw).1)
  have missingIssReopen : row'.state ≠ .Closed → (sndState inc2.agreed inc2.proto).iss = none →
      row'.reopen = row.reopen := by
    intro live missing
    obtain ⟨_, _, _, trace⟩ := hinc2_ok
    have absent : TcpProtoSpec.SendStream.NoIss inc2.agreed inc2.proto :=
      TcpProtoSpec.SendStream.noIss_inv _ trace.events_ok missing
    have phaseNot : phase inc2.agreed inc2.proto ≠ .synchronized := by
      intro sync
      unfold phase established at sync
      simp only [absent.synAcked, absent.fin, absent.syns, Option.isSome_none,
        Bool.and_false, Bool.false_or, Bool.or_false, List.isEmpty_nil] at sync
      split at sync <;> simp_all
      split at sync <;> contradiction
    have four : HasFourTuple row'.state := hcore.hasFourTuple_iff.mpr ready0.live
    have fresh : row'.state = .SynSent ∨ row'.state = .SynReceived := by
      rw [hrm'.phase_eq] at phaseNot
      cases st : row'.state <;> simp [rowPhase, st, HasFourTuple] at phaseNot four ⊢
    have flagEq : row'.reopen.from_tw = row.reopen.from_tw := hcore.fresh_back fresh
    have floorEq : row'.reopen.prev_max = row.reopen.prev_max := hcore.reopen_prev_max_eq
    cases a : row'.reopen
    cases b : row.reopen
    rw [a, b] at flagEq floorEq
    cases flagEq
    cases floorEq
    rfl
  have hRows'' : RowsInv mem laws config key cookieKey s'' cs' ((l ++ es) ++ evs) :=
    rowsInv_after_handoff hStep hR hRows hR' hClk'' hC_rows hPairs
      liveBefore retainedReopen missingIssReopen ordinary
  have hNB'' : NotBeforeInv mem laws s'' cs' ((l ++ es) ++ evs) :=
    notBefore_after hStep hRows hNB hC_nb
  have hDue'' : DueInv mem laws s'' cs' ((l ++ es) ++ evs) :=
    due_after hStep hRows hDue hC_due
  -- Prove `HostQueueInv`.
  obtain ⟨ost, host0, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState ((l ++ es) ++ evs) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    exact TcpLayerTopTimersTickShared.owedFrom_append_unchanged (hevs_owed ost)
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ evs) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    exact TcpLayerTopTimersTickShared.pendingReportsFrom_append_unchanged (hevs_prs prs)
  have hlive' : row'.state ≠ .Closed := (hcore.ne_closed_listen ready0.live).1
  have hlive0 : row.state ≠ .Closed := by
    intro hc; have hf : HasFourTuple row.state := ready0.live; rw [hc] at hf; exact hf
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ evs) :=
    { owed_match := by
        refine ⟨ost, host', by rw [hs''_ol]; exact hq1,
          fun k hk => by rw [hs''_ol] at hk; rw [hs''_owed, hs''_os]; exact hq2 k hk,
          hq3, ?_, ?_⟩
        · intro n entry hmem
          obtain ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs0, hidr, hrs, hm⟩ := hq4 n entry hmem
          rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
          · subst j; subst r0
            exact ⟨at_, row', ends, sq, tos0, hop0, tp, tv, te, hslot'',
              (recordId_eq hStep).trans hidr, hcore.reset_eq.trans hrs, hm⟩
          · exact ⟨j, r0, ends, sq, tos0, hop0, tp, tv, te, hs_new, hidr, hrs, hm⟩
        · intro j r0 ends sq tos0 hop0 tp tv te hs0 hrs
          rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            rw [recordId_eq hStep]
            exact hq5 at_ row ends sq tos0 hop0 tp tv te hslot (hcore.reset_eq.symm.trans hrs)
          · exact hq5 j r0 ends sq tos0 hop0 tp tv te hs_old hrs
      deferred_rows_sync := fun ⟨j, r0, hs0, hst0, hbit⟩ => by
        rw [hs''_dm]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hq.deferred_rows_sync ⟨at_, row, hslot, hlive0, hbit⟩
        · exact hq.deferred_rows_sync ⟨j, r0, hs_old, hst0, hbit⟩
      deferred_row_logged := fun j r0 hs0 hst0 hbit => by
        rw [hs''_da]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [recordId_eq hStep]
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact List.mem_append_left _ (hq.deferred_row_logged at_ row hslot hlive0 hbit)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r0 hs_old hst0 hbit)
      deferred_tw_live := fun j r0 hs0 hst0 hbit => by
        rw [hs''_da]
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hcore.deferredTwLive (hq.deferred_tw_live at_ row hslot hlive0 hbit)
        · deferred_tw (hq.deferred_tw_live j r0 hs_old hst0 hbit)
      deferred_owed_imp := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_ol]; exact hq.deferred_owed_imp hm
      deferred_mask_bits := by rw [hs''_dm]; exact hq.deferred_mask_bits
      deferred_at_far := fun hm => by
        rw [hs''_dm] at hm; rw [hs''_da]; exact hq.deferred_at_far hm
      reports_owed_sound := fun hro0 j r0 hs0 => by
        rw [hs''_ro] at hro0
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.reports_eq]; exact hq.reports_owed_sound hro0 at_ row hslot
        · exact hq.reports_owed_sound hro0 j r0 hs_old
      advice_owed_sound := fun hao0 j r0 hs0 => by
        rw [hs''_ao] at hao0
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          have hna : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed :=
            hcore.neg_advice_eq
          rw [hna]
          exact hq.advice_owed_sound hao0 at_ row hslot
        · exact hq.advice_owed_sound hao0 j r0 hs_old
      pending_reports_match := by
        refine ⟨prs, hprs', hprs_nd, fun j r0 hs0 => ?_, fun n rp => ?_⟩
        · rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
          · subst j; subst r0
            unfold rowPendingReports; rw [hcore.reports_eq]
            exact hp2 at_ row hslot
          · exact hp2 j r0 hs_old
        · rw [hp3 n rp]
          constructor
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_before hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_new⟩
            · subst j; subst r0
              exact ⟨at_, row', hslot'', (recordId_eq hStep).trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_new, hidr, hr⟩
          · rintro ⟨j, r0, hs0, hidr, hr⟩
            rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
            · subst j; subst r0
              exact ⟨at_, row, hslot, (recordId_eq hStep).symm.trans hidr,
                by unfold rowPendingReports at hr ⊢; rw [← hcore.reports_eq]; exact hr⟩
            · exact ⟨j, r0, hs_old, hidr, hr⟩ }
  -- Prove `Kept` and `TcpTopRel`.
  have hKept'' : Kept (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) tcpReading
      ((l ++ es) ++ evs) (h ++ [.down (.unit hd.requested out'.val)]) :=
    kept_append_emit_burst rel'.kept haux_kinds rfl hR' hrd_down ⟨ost, host'⟩ ⟨prs, hprs'⟩ hnd'
  have noActiveOpen : NoActiveOpen (toHostLog evs) := by
    rw [toHostLog_emitCallsEvs]
    apply NoActiveOpen.taggedList
    intro tag member _ _ _ _ equal
    rcases List.mem_cons.mp member with rfl | member
    · cases equal
    · obtain ⟨kind, present, rfl⟩ := List.mem_map.mp member
      rcases haux_kinds kind present with ⟨c, rfl⟩ | rfl <;> cases equal
  have hRel'' : TcpTopRel mem laws config key cookieKey s'' ((l ++ es) ++ evs)
      (h ++ [.down (.unit hd.requested out'.val)]) :=
    ⟨hKept'', hClk'', hQ'', ⟨cs', hR', hRows'', hNB'', hDue''⟩,
      rel'.no_wire_close.appendCalls hevs_nwc, rel'.no_rtt_cleared.appendCalls hevs_nrc, rel'.open_first.appendCalls noActiveOpen⟩
  -- Prove `r.At` and `OnTime`.
  have hclk_form : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) evs := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hevs_time
  -- Extract protocol extension `inc2.proto = inc.proto ++ ext` with no `.received` events at `t`.
  have hext_props : (∀ e ∈ ext, ∀ rx, e ≠ Event.received rx) ∧ (∀ e ∈ ext, e.time = t) := by
    have hp := proto_appendOwn_emit t tx aux haux_kinds rfl
    exact ⟨fun e he rx => (hp e he).1 rx, fun e he => (hp e he).2⟩
  have howned : ActiveRowOwns mem laws s'' ((l ++ es) ++ evs) nm inc2 :=
    ⟨at_, row', hslot'', hlive', recordId_eq hStep, hrm'⟩
  have hno_unm : ∀ e ∈ evs, ∀ t0 fb, e ≠ .unmatchedIcmp t0 fb := by
    intro e he _ _ heq
    rw [heq] at he
    unfold evs emitCallsEvs at he
    obtain ⟨_, _, hc⟩ := List.mem_map.mp he
    cases hc
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ es) evs
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step hci hR hRows hClk'' hQ'' hR' hRows''
      (le_refl t) (by rw [hs''_clk]) (active_before hStep hlive0) hStep.cs_nm hStep.cs'_nm
      hStep.cs'_other (fun n named => (names_after hStep n).mp named) hStep.agreed_eq ?_
      (Or.inl ⟨⟨ext, hproto_ext, hext_props.1, hext_props.2⟩, howned⟩) hno_unm
    intro j r0 cur hact
    rcases active_after hStep hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨ext, hproto_ext, hext_props.1⟩, recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  exact ⟨s'', out', evs, hemit, hout'_len,
    by simpa only [List.append_assoc] using hRel'', hAt, hOnTime⟩

end HostBurstAndAssembly

#print axioms timer_row_emit

end TcpLayerTopTimersRowEmit
