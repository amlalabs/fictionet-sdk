import TcpLayer.Lemmas.Timers.Row.Emit.Inputs
import TcpLayer.Lemmas.Data.General.Go.Reads.Reopens
import TcpLayer.Lemmas.Data.Send
import TcpLayer.Lemmas.Handshake.Host.ReadsSwap
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Handshake.Conn.Specs
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace
import TcpLayer.Lemmas.Handshake.SynSent.Drop.Row
import TcpLayer.Lemmas.Timers.Tick.Shared
import TcpLayer.Lemmas.Timers.Row.Emit.Active
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpProtoSpec.Progress

/-! # TcpLayerTopTimersRowEmitResidual: IncReopens after the emit -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue NoNewAck)
open TcpLayerTopRowsInvPlus (ReopenKept RecordsInv RowRecords RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit prepare_row_origin_spec
  emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw reopenKept_of_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual rowEmitInputs_of_residual
  timer_row_emit_of_residual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section SynAckTsAndReopens

/-- `IncReopens` of a record ending in `prev, inc`: the reopening of `inc` from `prev`. -/
theorem incReopens_last_pair {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} : ∀ (xs : List (Inc Msg)) (prev inc : Inc Msg),
    IncReopens cfgOf secret tolPpm (xs ++ [prev, inc]) → inc.start = .reopened →
    ∀ net, network prev.pair = some net →
      ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto inc.agreed inc.proto
        (proj (entries (resumedOwn (([] : List (Inc Msg)).map Inc.toConn))))
  | [], _, _, h, hreop, net, hnet => h.1 hreop net hnet
  | [_], prev, inc, h, hreop, net, hnet =>
    incReopens_last_pair [] prev inc h.2 hreop net hnet
  | _ :: y :: ys, prev, inc, h, hreop, net, hnet =>
    incReopens_last_pair (y :: ys) prev inc h.2 hreop net hnet

/-- **`RowEmitStepResidual.reopens_ok` discharge**: preserves `IncReopens` across
`[.entry (.sent tx more)]` unconditionally whenever `inc.start ≠ .reopened ∧ inc.start.isResumed = false`
OR `tx.seg.isSyn = false ∨ (sndState inc.agreed inc.proto).iss.isSome = true`, isolating ONLY
`ReopenIsnOk` when `inc.start = .reopened ∧ tx.seg.isSyn = true ∧ (sndState inc.agreed inc.proto).iss = none`. -/
theorem reopens_ok_after_emit {config : memory.Config} {key : Std.Array U8 32#usize}
    {init : List (Inc Msg)} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hre0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (init ++ [inc]))
    (hlinked : Linked none ((init ++ [inc]).map Inc.toConn))
    (hpairs : PairsLinked (init ++ [inc]))
    (hpt : ∀ d ∈ init, ∀ ev ∈ d.proto, ev.time ≤ tx.t)
    (_hno_rst : tx.seg.header.flags.rst = false)
    (hvalid' : ∀ net, network inc.pair = some net →
      ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed (inc.proto ++ [.sent tx]))
    (hreop_first_syn : inc.start = .reopened → tx.seg.isSyn = true →
      (sndState inc.agreed inc.proto).iss = none →
      ∀ prev, init.getLast? = some prev →
        ReopenIsnOk prev.agreed prev.proto tx.seg.header.seq) :
    IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
      (init ++ [Inc.appendOwn inc [.entry (.sent tx more)]]) := by
  let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
  have hproto2 : inc2.proto = inc.proto ++ [.sent tx] := by rw [appendOwn_proto]; rfl
  by_cases hreop : inc.start = .reopened
  · by_cases hfirst : tx.seg.isSyn = true ∧ (sndState inc.agreed inc.proto).iss = none
    · -- `inc.start = .reopened` AND first `<SYN>` (`iss = none` → `some tx.seg.header.seq`)
      have haux : ∀ (xs : List (Inc Msg)),
          IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc]) →
          PairsLinked (xs ++ [inc]) →
          (∀ prev, xs.getLast? = some prev → ReopenIsnOk prev.agreed prev.proto tx.seg.header.seq) →
          IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc2]) := by
        intro xs
        induction xs with
        | nil => intro _ _ _; trivial
        | cons a rest ih =>
          intro hre_x hpl_x hri_x
          cases rest with
          | nil =>
            simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
            simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
            refine ⟨fun hst net hnet => ?_, trivial⟩
            have hpair_eq : inc.pair = a.pair := by
              rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
              · exact h
              · rw [hreop] at h1; cases h1
              · rw [hreop] at h2; cases h2
            have hro := hre_x.1 hreop net hnet
            have hvc' := hvalid' net (by rw [hpair_eq]; exact hnet)
            have hlast_a : ([a] : List (Inc Msg)).getLast? = some a := rfl
            have hres0 := reopenOkUntimed_snoc_sent_opened hro hvc'
              (fun _ _ _ => hri_x a hlast_a)
            have hag2 : inc2.agreed = inc.agreed := rfl
            simpa only [hproto2, hag2, List.map_nil, resumedOwn, entries, proj, List.filterMap_nil] using hres0
          | cons b rest' =>
            simp only [List.cons_append, IncReopens] at hre_x ⊢
            simp only [List.cons_append, PairsLinked] at hpl_x
            refine ⟨fun hst net hnet => ?_, ih hre_x.2 hpl_x.2 (fun prev hp => hri_x prev (by simpa using hp))⟩
            have hown_eq : resumedOwn ((rest' ++ [inc2]).map Inc.toConn) =
                resumedOwn ((rest' ++ [inc]).map Inc.toConn) := by
              cases rest' with
              | nil =>
                simp only [List.nil_append, List.map_cons, List.map_nil, resumedOwn]
                have h1 : inc2.toConn.start = inc.start := rfl
                have h2 : inc.toConn.start = inc.start := rfl
                rw [h1, h2, hreop]; rfl
              | cons _ _ => rfl
            have := hre_x.1 hst net hnet
            rwa [hown_eq]
      exact haux init hre0 hpairs (hreop_first_syn hreop hfirst.1 hfirst.2)
    · -- `inc.start = .reopened` AND `iss` is unchanged (`syn = false ∨ iss.isSome = true`)
      have hiss_eq : (sndState inc.agreed (inc.proto ++ proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))))).iss =
          (sndState inc.agreed inc.proto).iss := by
        have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
        rw [hp, TcpLayerTopTimersSendRfc.sndState_snoc_sent]
        unfold sndStep; dsimp only
        split
        · rfl
        · cases hiss : (sndState inc.agreed inc.proto).iss with
          | some _ => rfl
          | none =>
            have hsf : tx.seg.isSyn = false := by
              cases hs : tx.seg.isSyn
              · rfl
              · exact absurd ⟨hs, hiss⟩ hfirst
            rw [hsf]; simp only [Bool.false_eq_true, ↓reduceIte, hiss]
      have hext_eq : TcpLayerTopDataOnTime.extendOwn inc [.entry (.sent tx more)] =
          Inc.appendOwn inc [.entry (.sent tx more)] := rfl
      rw [← hext_eq]
      exact TcpLayerTopDataGeneralGoReadsReopens.incReopens_extendOwn_live hre0 hlinked hpairs hpt
        (fun ev hev => by
          have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
          rw [hp, List.mem_singleton] at hev; subst hev; rfl)
        (fun z hz => by
          have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
          rw [hp] at hz; simp at hz)
        (fun t0 ht0 => by
          have hp : proj (entries ([Ev.entry (Entry.sent tx more)] : List (Ev Msg))) = [.sent tx] := rfl
          rw [hp] at ht0; simp at ht0)
        hiss_eq
        (fun net hnet => by rw [hext_eq, hproto2]; exact hvalid' net hnet)
  · by_cases hres : inc.start.isResumed = false
    · exact TcpLayerTopHandshakeHostReadsSwap.incReopens_replace_last
        (tcpLocalConfigOf config.receive_bytes) key 0 inc inc2 rfl hreop hres init hre0
    · -- `inc.start.isResumed = true`: handle directly via `Linked` + `PairsLinked` + `hvalid'` (never needs `hiss`)
      have hres_t : inc.start.isResumed = true := by cases h : inc.start.isResumed <;> simp_all
      cases hcs : inc.start with
      | fresh | listen | reopened => rw [hcs] at hres_t; cases hres_t
      | resumed r =>
        have haux_res : ∀ (prev : Option (Conn Msg)) (xs : List (Inc Msg)),
            IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc]) →
            Linked prev ((xs ++ [inc]).map Inc.toConn) →
            PairsLinked (xs ++ [inc]) →
            (∀ d ∈ xs, ∀ ev ∈ d.proto, ev.time ≤ tx.t) →
            IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (xs ++ [inc2]) := by
          intro prev xs
          induction xs generalizing prev with
          | nil => intro _ _ _ _; trivial
          | cons a rest ih =>
            intro hre_x hlk_x hpl_x hpt_x
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
              exact ⟨fun hst => absurd hst hreop, trivial⟩
            | cons b rest' =>
              cases rest' with
              | nil =>
                simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
                simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at hlk_x
                simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
                refine ⟨fun hst_b net hnet => ?_, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
                  (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))⟩
                have hro := hre_x.1 hst_b net hnet
                have hpair_ba : b.pair = a.pair := by
                  rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hst_b] at h1; cases h1
                  · rw [hst_b] at h2; cases h2
                have hpair_cb : inc.pair = b.pair := by
                  rcases hpl_x.2.1 with h | ⟨h1 | h2, _⟩
                  · exact h
                  · rw [hcs] at h1; cases h1
                  · rw [hcs] at h2; cases h2
                have hfol_ab := hlk_x.1
                have hfol_bc := hlk_x.2.1
                have hbc_car := hfol_bc.2.2
                rw [hcs] at hbc_car
                obtain ⟨a', ha'_eq, hc_car, hc_ag, _⟩ := hbc_car
                obtain rfl : a' = a.toConn := Option.some.inj ha'_eq.symm
                have hab_car := hfol_ab.2.2
                rw [hst_b] at hab_car
                obtain ⟨x0, y0, m0, ha_last, _⟩ := hab_car
                have hvalid_c' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 a.agreed
                    (a.proto.dropLast ++ proj (entries inc2.own)) := by
                  have h1 := hvalid' net (by rw [hpair_cb, hpair_ba]; exact hnet)
                  rw [hc_ag] at h1
                  have hpeq : inc.proto ++ [.sent tx] =
                      a.proto.dropLast ++ proj (entries inc2.own) := by
                    rw [← hproto2]
                    show proj (entries (inc.carried ++ (inc.own ++ [.entry (.sent tx more)]))) =
                      (proj (entries (a.carried ++ a.own))).dropLast ++ proj (entries (inc.own ++ [.entry (.sent tx more)]))
                    rw [hc_car, TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append,
                      TcpProtoSpec.resumeCarried_proj,
                      TcpLayerTopDataGeneralGoReadsReopens.proj_entries_dropLast_of_received ha_last]
                    rfl
                  rwa [hpeq] at h1
                obtain ⟨hva, hvb, hopen, hisn, hret, hTie⟩ := hro
                refine ⟨hva, hvb, hopen, hisn, fun hlast => ?_, hTie⟩
                refine ⟨by simpa [resumedOwn, inc2, Inc.appendOwn, hcs, Start.isResumed] using hvalid_c', ?_⟩
                intro last hgl ev hev
                have hst' : inc2.toConn.start = .resumed r := hcs
                simp only [List.map_cons, List.map_nil, resumedOwn, hst', Start.isResumed,
                  ↓reduceIte] at hev
                have hown_mem : ev ∈ proj (entries inc.own) ∨ ev = .sent tx := by
                  have h1 : proj (entries inc2.own) = proj (entries inc.own) ++ [.sent tx] := by
                    show proj (entries (inc.own ++ [.entry (.sent tx more)])) = _
                    rw [TcpLayerTopDataRfc.entries_append, TcpLayerTopDataRfc.proj_append]; rfl
                  rw [h1, List.mem_append, List.mem_singleton] at hev
                  exact hev
                rcases hown_mem with h1 | rfl
                · exact (hret hlast).2 last hgl ev
                    (by simpa [resumedOwn, hcs, Start.isResumed] using h1)
                · exact hpt_x b (List.mem_cons_of_mem a List.mem_cons_self) last
                    (List.mem_of_getLast? hgl)
              | cons c rest'' =>
                simp only [List.cons_append, IncReopens] at hre_x ⊢
                simp only [List.cons_append, List.map_cons, Linked] at hlk_x
                simp only [List.cons_append, PairsLinked] at hpl_x
                exact ⟨hre_x.1, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
                  (fun u hu => hpt_x u (List.mem_cons_of_mem a hu))⟩
        exact haux_res none init hre0 hlinked hpairs hpt

end SynAckTsAndReopens

#print axioms reopens_ok_after_emit

end TcpLayerTopTimersRowEmitResidual
