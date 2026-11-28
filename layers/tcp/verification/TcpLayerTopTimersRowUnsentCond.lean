import TcpLayerTopTimersRowUnsent
import TcpLayerTopTimersRowEmitInputs

/-! # `Layer.unsent` condition and `HostLinkMtuZero` producers (`TcpLayerTopTimersRowUnsentCond`)

Completes the proof infrastructure around `TcpLayerTopTimersRowUnsent`:

1. **Complete `HostLinkMtuZero` inductive invariance (`HostLinkMtuZeroPreserved`)**:
   * Proves `HostLinkMtuZero` (`s.link_mtu = (0#u32, 0#u32)`) preservation across every
     remaining `Tcp`, `Takes`, `Holds`, `Layer`, and `Api` operation (`unblocked`,
     `wrap`, `want`, `release`, `refused`, `pull`, `host_call` across all 8 host call
     variants, `report`, `tick_row_for_take`, `take_general`, `take`, `take_with_ce`,
     and `arrive`), complementing `hostLinkMtuZero_new`, `hostLinkMtuZero_step_clock`,
     `hostLinkMtuZero_prepare`, `hostLinkMtuZero_emit`, `hostLinkMtuZero_unsent`, and
     `hostLinkMtuZero_deferred` from `TcpLayerTopTimersRowUnsent`.
   * Proves formal independence (`hostLinkMtuZero_not_implied_by_tcpTopInvPlus`):
     neither `TcpTopRel` nor `TcpTopInvPlus` restricts `s.link_mtu`, so `HostLinkMtuZero`
     must be threaded inductively from `Tcp.new`.
   * Exports `meetsRfc_pair_hostLinkMtuZero`, pairing any candidate relation `Rel` with
     `HostLinkMtuZero` across `MeetsRfc` without modifying `TcpLayerTopInv`.

2. **`timer_resent_end` and `CallsEv.unsentSeg` frame equivalences (`UnsentEmitEquiv`)**:
   * Proves that restoring `send_cold.timer_resent_end` on `after` (producing `row'`)
     preserves `SentCorePreserved`, every `Part.Same`, `RowMatchesInc`, `ChangedRows`,
     `ChangedNotBefore`, `ChangedDue`, `RowRecovery`, `RowReads`, `RowPathCong`,
     `RowSackCong`, and `ReopenKept`.
   * Proves call-log equivalence between `[CallsEv.unsentSeg ..]` and
     `emitCallsEvs .. emitAuxNil` on `toHostLog` and `AckDeferredBelow`.
   * Exports `recordsInv_after_unsent` and `recordsInv_unsent_non_row` for
     `RecordsPreserved.unsent`.

3. **`UnsentSentCond` and `timerRowUnsent` producers from `RowEmitResidual`
   (`UnsentCondAndTimerRowUnsent`)**:
   * Extracts `SendOk` and all 7 `UnsentSentCond.valid_extra` conjuncts directly from
     `ValidTraceUntimed` on `inc.proto ++ [.sent tx]`.
   * Proves `ackDeadlinesLive_of_recoverable` from `Recoverable (l ++ es) s'.clock.val`,
     and builds `UnsentSentCond` (`unsentSentCond_of_emitResidual_and_recoverable`) from
     `RowEmitResidual`.
   * Exports `timer_row_unsent_of_emitResidual`, discharging the `timerRowUnsent`
     obligation directly from `RowEmitResidual` and `HostLinkMtuZero s'` without needing
     a `Recoverable` premise outside `OnTime`.

4. **End-to-end `MeetsRfc` join eliminating `hostLinkMtuZero` and `timerRowUnsentCond`
   (`AssemblyJoinOfEmitResidual`)**:
   * Wires `meetsRfc_pair_hostLinkMtuZero` and `timer_row_unsent_of_emitResidual` directly
     into `TcpLayerTopAssemblyPhase4Join`, exporting `prepareStepHz_of_plus_emitResidual`,
     `tcp_meets_rfc_plus_of_data_close_plus_hz`, `tcp_meets_rfc_plus_joined_of_emitResidual`,
     and `tcp_meets_rfc_plus_joined_rel_of_emitResidual` with both `hostLinkMtuZero` and
     `timerRowUnsentCond` eliminated.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowBounds_of_rowsInv rowMatchesInc_frame rowMatchesInc_row_step
  Inc.appendOwn appendOwn_entries appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (ReopenKept RowRecords RecordsInv TcpTopInvPlus recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersChosen (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitSentTag emitCallsEvs prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec
  changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil emitBaseKeptObs
  emit_ports_from_pair emit_obs_kept_base rowMatchesInc_after_emit rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual RowEmitResidual)
open TcpLayerTopTimersRowUnsent (HostLinkMtuZero hostLinkMtuZero_new hostLinkMtuZero_step_clock
  hostLinkMtuZero_prepare hostLinkMtuZero_emit hostLinkMtuZero_unsent hostLinkMtuZero_deferred
  refused_chosen_row_eq_unsent_chosen UnsentSentCond timerRowUnsent_of_cond)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowUnsentCond

/-! ## Section 1: Complete `HostLinkMtuZero` Inductive Invariance -/

section HostLinkMtuZeroPreserved

theorem hostLinkMtuZero_owe_with_ts {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32}
    (hz : HostLinkMtuZero s)
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsp tsv tse = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.owe_with_ts at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain rfl := ok_inj h; exact hz
  · cases reply with
    | None => obtain rfl := ok_inj h; exact hz
    | Reset _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h; exact hz
    | ResetAck _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain rfl := ok_inj h; exact hz

theorem hostLinkMtuZero_settle_listen {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {b : Bool}
    (hz : HostLinkMtuZero s)
    (h : Tcp.settle_listen mem s at_ = ok (b, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.settle_listen at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz
  | some _ =>
    obtain ⟨cf, _, h⟩ := bind_ok_inv h
    cases cf with
    | false =>
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      subst hs; exact hz
    | true =>
      obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases o1 with
      | none =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        subst hs; exact hz

theorem hostLinkMtuZero_clear_deferred {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    (hz : HostLinkMtuZero s)
    (h : Tcp.clear_deferred mem s = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.clear_deferred at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain rfl := ok_inj h; exact hz
  · obtain rfl := ok_inj h; exact hz

theorem hostLinkMtuZero_unblocked {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    (hz : HostLinkMtuZero s)
    (h : (tcpTakes mem).LayerInst.unblocked s = ok s') :
    HostLinkMtuZero s' := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' at h
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at h
  split at h
  · exact hostLinkMtuZero_clear_deferred mem hz h
  · obtain rfl := ok_inj h; exact hz

theorem hostLinkMtuZero_wrap {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {rq : fictionet_core.layer.NoUnit} {out out' : Slice U8}
    (_hz : HostLinkMtuZero s)
    (_h : (tcpTakes mem).LayerInst.wrap s now rq out = ok (s', out')) :
    HostLinkMtuZero s' := by
  cases rq

theorem hostLinkMtuZero_want {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {rq : fictionet_core.layer.NoUnit}
    (_hz : HostLinkMtuZero s)
    (_h : (tcpTakes mem).LayerInst.want s now rq = ok s') :
    HostLinkMtuZero s' := by
  cases rq

theorem hostLinkMtuZero_release {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {refused : Option Unit}
    (hz : HostLinkMtuZero s)
    (h : (tcpTakes mem).HoldsInst.release s now refused = ok s') :
    HostLinkMtuZero s' := by
  change Tcp.Insts.Fictionet_coreLayerHoldsTuple.release mem s now refused = ok s' at h
  unfold Tcp.Insts.Fictionet_coreLayerHoldsTuple.release at h
  obtain rfl := ok_inj h
  exact hz

theorem hostLinkMtuZero_takes_refused {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {why : Ur}
    (hz : HostLinkMtuZero s)
    (h : (tcpTakes mem).refused s now why = ok s') :
    HostLinkMtuZero s' := by
  change
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.refused
      mem s now why = ok s' at h
  unfold
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.refused
    at h
  obtain rfl := ok_inj h
  exact hz

theorem hostLinkMtuZero_pull_report {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {p : fictionet_core.layer.Pulled Ab}
    (hz : HostLinkMtuZero s)
    (h : Tcp.pull_report mem s = ok (p, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.pull_report at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
  subst hs
  exact hz

theorem hostLinkMtuZero_pull_report_at {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {p : fictionet_core.layer.Pulled Ab}
    (hz : HostLinkMtuZero s)
    (h : Tcp.pull_report_at mem s now = ok (p, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.pull_report_at at h
  obtain ⟨⟨_, s1⟩, hclk, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  exact hostLinkMtuZero_pull_report mem (hostLinkMtuZero_step_clock mem hz hclk) h

theorem hostLinkMtuZero_pull {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {p : fictionet_core.layer.Pulled Ab}
    (hz : HostLinkMtuZero s)
    (h : (tcpTakes mem).pull s now = ok (p, s')) :
    HostLinkMtuZero s' := by
  change
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      mem s now = ok (p, s') at h
  unfold
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
    at h
  split at h
  · exact hostLinkMtuZero_pull_report_at mem hz h
  · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    subst hs; exact hz

theorem hostLinkMtuZero_flush_row_reset {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (hz : HostLinkMtuZero s)
    (h : Tcp.flush_row_reset mem s at_ = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.flush_row_reset at h
  obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain rfl := ok_inj h; exact hz
  | some r =>
    dsimp only at h
    cases hrr : r.reset with
    | None =>
      simp only [hrr] at h
      obtain rfl := ok_inj h; exact hz
    | Owed _ _ _ _ _ _ _ =>
      simp only [hrr] at h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact hostLinkMtuZero_owe_with_ts mem (by exact hz) h

theorem hostLinkMtuZero_host_open_active {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize}
    {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_open_active mem s now row la lp ra rp = ok (ans, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_open_active at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | some network =>
    obtain ⟨o1, _, h⟩ := bind_ok_inv h
    dsimp only at h
    split at h
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
    · obtain ⟨b1, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
      · cases o1 with
        | none =>
          obtain ⟨b2, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨b3, _, h⟩ := bind_ok_inv h
            split at h
            · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
            · obtain ⟨self1, hfl, h⟩ := bind_ok_inv h
              have hz1 := hostLinkMtuZero_flush_row_reset mem hz hfl
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨⟨o2, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry_apply_pair] at h
              cases o2 with
              | none =>
                obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
              | some _ =>
                obtain ⟨⟨res, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry_apply_pair] at h
                cases res with
                | Ok _ =>
                  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
                | Err _ =>
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
          · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
        | some _ =>
          obtain ⟨⟨_, b2⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          split at h
          · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
          · obtain ⟨o2, _, h⟩ := bind_ok_inv h
            cases o2 with
            | none =>
              obtain ⟨b3, _, h⟩ := bind_ok_inv h
              split at h
              · obtain ⟨b4, _, h⟩ := bind_ok_inv h
                split at h
                · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
                · obtain ⟨self1, hfl, h⟩ := bind_ok_inv h
                  have hz1 := hostLinkMtuZero_flush_row_reset mem hz hfl
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨o3, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry_apply_pair] at h
                  cases o3 with
                  | none =>
                    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
                  | some _ =>
                    obtain ⟨⟨res, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry_apply_pair] at h
                    cases res with
                    | Ok _ =>
                      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
                    | Err _ =>
                      obtain ⟨_, _, h⟩ := bind_ok_inv h
                      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
              · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
            | some _ =>
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

theorem hostLinkMtuZero_host_open_passive {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {row : Usize} {lp : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_open_passive mem s row lp bound = ok (ans, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_open_passive at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
    · cases o with
      | none =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨self1, hfl, h⟩ := bind_ok_inv h
          have hz1 := hostLinkMtuZero_flush_row_reset mem hz hfl
          obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          cases o1 with
          | none =>
            obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
          | some _ =>
            obtain ⟨⟨res, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            cases res with
            | Ok _ =>
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
            | Err _ =>
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
        · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
      | some _ =>
        obtain ⟨o1, _, h⟩ := bind_ok_inv h
        cases o1 with
        | none =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨self1, hfl, h⟩ := bind_ok_inv h
            have hz1 := hostLinkMtuZero_flush_row_reset mem hz hfl
            obtain ⟨⟨o2, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            cases o2 with
            | none =>
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
            | some _ =>
              obtain ⟨⟨res, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry_apply_pair] at h
              cases res with
              | Ok _ =>
                obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
              | Err _ =>
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
          · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
        | some _ =>
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

theorem hostLinkMtuZero_host_send {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {data : Slice U8} {urgent : Bool}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_send mem s now nm data urgent = ok (ans, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_send at h
  obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | some _ =>
    dsimp only at h
    split at h
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨res, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases res with
      | Ok _ =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

theorem hostLinkMtuZero_host_receive {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {out out' : Slice U8} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_receive mem s now nm out = ok (ans, s', out')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_receive at h
  obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs; exact hz
  | some _ =>
    dsimp only at h
    split at h
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
      obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs; exact hz
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨r, _, h⟩ := bind_ok_inv h
      cases r with
      | Ready =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs; exact hz
      | Closing =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs; exact hz
      | DoesNotExist =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs; exact hz

theorem hostLinkMtuZero_host_close {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_close mem s now nm = ok (ans, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_close at h
  obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | some _ =>
    dsimp only at h
    split at h
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨res, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      cases res with
      | Ok _ =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

theorem hostLinkMtuZero_host_abort {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_abort mem s now nm = ok (ans, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_abort at h
  obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | some _ =>
    dsimp only at h
    split at h
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨res, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      cases res with
      | Ok _ =>
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
      | Err _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

theorem hostLinkMtuZero_host_set {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_set mem s now nm setting = ok (ans, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_set at h
  obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  cases o with
  | none =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
  | some _ =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz

theorem hostLinkMtuZero_host_call {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {call : fictionet_interface_streams.tcp.TcpHostCall}
    {data out out' : Slice U8} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (hz : HostLinkMtuZero s)
    (h : Tcp.host_call mem s now call data out = ok (ans, s', out')) :
    HostLinkMtuZero s' := by
  unfold Tcp.host_call at h
  obtain ⟨⟨now1, self1⟩, hclk, h⟩ := bind_ok_inv h
  have hz1 := hostLinkMtuZero_step_clock mem hz hclk
  simp only [uncurry_apply_pair] at h
  cases call with
  | OpenActive row la lp ra rp =>
    obtain ⟨⟨_, self2⟩, hc, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs
    exact hostLinkMtuZero_host_open_active mem hz1 hc
  | OpenPassive row lp bound =>
    obtain ⟨⟨_, self2⟩, hc, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs
    exact hostLinkMtuZero_host_open_passive mem hz1 hc
  | Send nm urgent =>
    obtain ⟨⟨_, self2⟩, hc, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs
    exact hostLinkMtuZero_host_send mem hz1 hc
  | Receive nm =>
    exact hostLinkMtuZero_host_receive mem hz1 h
  | Close nm =>
    obtain ⟨⟨_, self2⟩, hc, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs
    exact hostLinkMtuZero_host_close mem hz1 hc
  | Abort nm =>
    obtain ⟨⟨_, self2⟩, hc, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs
    exact hostLinkMtuZero_host_abort mem hz1 hc
  | Status _ =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs
    exact hz1
  | Set nm setting =>
    obtain ⟨⟨_, self2⟩, hc, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hs, _⟩ := Prod.mk.inj hs; subst hs
    exact hostLinkMtuZero_host_set mem hz1 hc

theorem hostLinkMtuZero_api_call {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : HostQ} {ans : HostA}
    (hz : HostLinkMtuZero s)
    (h : (tcpHostApi mem).call s now q = ok (ans, s')) :
    HostLinkMtuZero s' := by
  unfold tcpHostApi at h
  dsimp only at h
  obtain ⟨⟨_, self1, _⟩, hc, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
  subst hs
  exact hostLinkMtuZero_host_call mem hz hc

theorem hostLinkMtuZero_report {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {e : fictionet_interface_datagrams.Errored (Slice U8)}
    (hz : HostLinkMtuZero s)
    (h : Tcp.report mem s e = ok s') :
    HostLinkMtuZero s' := by
  unfold Tcp.report at h
  split at h
  · obtain rfl := ok_inj h; exact hz
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    dsimp only at h
    split at h
    · obtain rfl := ok_inj h; exact hz
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain rfl := ok_inj h; exact hz
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none => obtain rfl := ok_inj h; exact hz
        | some p =>
          rcases p with ⟨_, _⟩
          dsimp only at h
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          cases o1 with
          | none => obtain rfl := ok_inj h; exact hz
          | some _ =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            split at h
            · obtain rfl := ok_inj h; exact hz
            · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry_apply_pair] at h
              iterate 26 obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨o2, _, h⟩ := bind_ok_inv h
              cases o2 with
              | none => obtain rfl := ok_inj h; exact hz
              | some _ =>
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨⟨o3, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry_apply_pair] at h
                cases o3 with
                | none => obtain rfl := ok_inj h; exact hz
                | some _ =>
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry_apply_pair] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨_, relisten⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry_apply_pair] at h
                  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
                  have hz1 : HostLinkMtuZero self1 := by
                    cases relisten with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                      obtain rfl := ok_inj hs1; exact hz
                    | true =>
                      simp only [↓reduceIte] at hs1
                      obtain ⟨⟨_, self2⟩, hsl, hs1⟩ := bind_ok_inv hs1
                      simp only [uncurry_apply_pair] at hs1
                      obtain rfl := ok_inj hs1
                      exact hostLinkMtuZero_settle_listen mem (by exact hz) hsl
                  split at h <;> (obtain rfl := ok_inj h; exact hz1)

theorem hostLinkMtuZero_tick_row_for_take {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {closed : Bool}
    (hz : HostLinkMtuZero s)
    (h : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.tick_row_for_take at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨_, _, expired_listen, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨self1, _⟩, hs1, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hz1 : HostLinkMtuZero self1 := by
    cases expired_listen with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨hs1, _⟩ := Prod.mk.inj (ok_inj hs1); subst hs1; exact hz
    | true =>
      simp only [↓reduceIte] at hs1
      obtain ⟨⟨_, self2⟩, hsl, hs1⟩ := bind_ok_inv hs1
      simp only [uncurry_apply_pair] at hs1
      obtain ⟨hs1, _⟩ := Prod.mk.inj (ok_inj hs1); subst hs1
      exact hostLinkMtuZero_settle_listen mem (by exact hz) hsl
  obtain ⟨self2, hs2, h⟩ := bind_ok_inv h
  have hz2 : HostLinkMtuZero self2 := by
    split at hs2 <;> (obtain rfl := ok_inj hs2; exact hz1)
  split at h <;> (obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2)

private theorem hostLinkMtuZero_take_row_tail {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    {self2 s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {tsp : Bool} {tse : U32}
    {t : Rw} {reply : arrive.Reply} {reported : Bool}
    {rst_tos : U8} {rst_hop : Option U8} {rst_tsv : U32} {relisten : Bool} {arr : Arrived}
    (hz2 : HostLinkMtuZero self2)
    (h : (do
      let self3 ←
        if relisten then do
          let (_, self4) ← Tcp.settle_listen mem { self2 with rows := t } at_
          ok self4
        else ok { self2 with rows := t }
      let self4 ←
        if reported then ok { self3 with reports_owed := true } else ok self3
      let b ← match reply with
        | arrive.Reply.None => ok true
        | arrive.Reply.Reset _ => ok false
        | arrive.Reply.ResetAck _ => ok false
      if b then ok (Arrived.Row at_, self4)
      else
        let ends ← ends_of network sp dp
        let self5 ← Tcp.owe_with_ts mem self4 ends reply rst_tos rst_hop tsp rst_tsv tse
        ok (Arrived.Row at_, self5)) = ok (arr, s')) :
    HostLinkMtuZero s' := by
  obtain ⟨self3, hs3, h⟩ := bind_ok_inv h
  have hz3 : HostLinkMtuZero self3 := by
    cases relisten with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs3
      obtain rfl := ok_inj hs3; exact hz2
    | true =>
      simp only [↓reduceIte] at hs3
      obtain ⟨⟨_, self4⟩, hsl, hs3⟩ := bind_ok_inv hs3
      simp only [uncurry_apply_pair] at hs3
      obtain rfl := ok_inj hs3
      exact hostLinkMtuZero_settle_listen mem (by exact hz2) hsl
  obtain ⟨self4, hs4, h⟩ := bind_ok_inv h
  have hz4 : HostLinkMtuZero self4 := by
    split at hs4 <;> (obtain rfl := ok_inj hs4; exact hz3)
  obtain ⟨b, _, h⟩ := bind_ok_inv h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz4
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨self5, howe, h⟩ := bind_ok_inv h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
    exact hostLinkMtuZero_owe_with_ts mem hz4 howe

private theorem ite_ok_fast {α : Type} {P : Prop} {p : Prop} [Decidable p]
    {a b : Result α} {r : α}
    (h : (if p then a else b) = ok r) (ha : a = ok r → P) (hb : b = ok r → P) : P := by
  cases ‹Decidable p› with
  | isFalse _ => exact hb h
  | isTrue _ => exact ha h

theorem hostLinkMtuZero_take_general {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {arr : Arrived}
    (hz : HostLinkMtuZero s)
    (h : Tcp.take_general mem s network bytes syns ce now = ok (arr, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.take_general at h
  obtain ⟨⟨_, self1⟩, hclk, h⟩ := bind_ok_inv h
  have hz1 := hostLinkMtuZero_step_clock mem hz hclk
  simp only [uncurry_apply_pair] at h
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  cases r with
  | Err _ =>
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
  | Ok _ =>
    dsimp only at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨b, _, h⟩ := bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨o1, _, h⟩ := bind_ok_inv h
      cases o1 with
      | none =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        apply ite_ok_fast h
        · intro h
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz1
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨self2, howe, h⟩ := bind_ok_inv h
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
          exact hostLinkMtuZero_owe_with_ts mem hz1 howe
      | some at_ =>
        obtain ⟨⟨b1, self2⟩, htk, h⟩ := bind_ok_inv h
        have hz2 := hostLinkMtuZero_tick_row_for_take mem hz1 htk
        simp only [uncurry_apply_pair] at h
        cases b1 with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨o2, _, h⟩ := bind_ok_inv h
          cases o2 with
          | none =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok_fast h
            · intro h
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨self3, howe, h⟩ := bind_ok_inv h
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
              exact hostLinkMtuZero_owe_with_ts mem hz2 howe
          | some _ =>
            obtain ⟨b2, _, h⟩ := bind_ok_inv h
            cases b2 with
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              apply ite_ok_fast h
              · intro h
                obtain ⟨b3, _, h⟩ := bind_ok_inv h
                cases b3 with
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨b4, _, h⟩ := bind_ok_inv h
                  cases b4 with
                  | true =>
                    simp only [↓reduceIte] at h
                    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry_apply_pair] at h
                    obtain ⟨⟨_, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry_apply_pair] at h
                    exact hostLinkMtuZero_take_row_tail mem hz2 h
              · intro h
                obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry_apply_pair] at h
                obtain ⟨⟨_, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry_apply_pair] at h
                exact hostLinkMtuZero_take_row_tail mem hz2 h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, _, h⟩ := bind_ok_inv h
          cases b2 with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok_fast h
            · intro h
              obtain ⟨b3, _, h⟩ := bind_ok_inv h
              cases b3 with
              | true =>
                simp only [↓reduceIte] at h
                obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨b4, _, h⟩ := bind_ok_inv h
                cases b4 with
                | true =>
                  simp only [↓reduceIte] at h
                  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs; exact hz2
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry_apply_pair] at h
                  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry_apply_pair] at h
                  exact hostLinkMtuZero_take_row_tail mem hz2 h
            · intro h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry_apply_pair] at h
              obtain ⟨⟨_, _, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry_apply_pair] at h
              exact hostLinkMtuZero_take_row_tail mem hz2 h

private theorem bind_ok_drop {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, f x = ok y :=
  let ⟨x, _, hf⟩ := bind_ok_inv h; ⟨x, hf⟩

private theorem bind_ok_drop2 {α β γ : Type} {m : Result (α × β)}
    {f : α → β → Result γ} {z : γ}
    (h : (do let (a, b) ← m; f a b) = ok z) : ∃ a b, f a b = ok z :=
  let ⟨⟨a, b⟩, _, hf⟩ := bind_ok_inv h; ⟨a, b, hf⟩

private theorem bind_ok_drop3 {α β γ δ : Type} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {z : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok z) : ∃ a b c, f a b c = ok z :=
  let ⟨⟨a, b, c⟩, _, hf⟩ := bind_ok_inv h; ⟨a, b, c, hf⟩

private theorem hz_of_prod_ok {M Bf Rn Rw Ow α : Type}
    {a b : α} {r s' : Tcp M Bf Rn Rw Ow}
    (h : ok (a, r) = ok (b, s')) (hr : HostLinkMtuZero r) : HostLinkMtuZero s' := by
  rw [← (Prod.mk.inj (ok_inj h)).2]
  exact hr

theorem hostLinkMtuZero_take {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {now : U64} {arr : Arrived}
    (hz : HostLinkMtuZero s)
    (h : Tcp.take mem s network bytes syns now = ok (arr, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.take at h
  obtain ⟨⟨_, self1⟩, hclk, h⟩ := bind_ok_inv h
  have hz1 := hostLinkMtuZero_step_clock mem hz hclk
  have hzr : ∀ (t : Rw), HostLinkMtuZero ({ self1 with rows := t } : Tcp M Bf Rn Rw Ow) :=
    fun _ => hz1
  simp only [uncurry_apply_pair] at h
  apply ite_ok_fast h
  · intro h
    iterate 24 (obtain ⟨_, h⟩ := bind_ok_drop h)
    apply ite_ok_fast h
    · intro h
      obtain ⟨o, h⟩ := bind_ok_drop h
      cases o with
      | none => exact hostLinkMtuZero_take_general mem hz1 h
      | some _ =>
        obtain ⟨o1, _, h⟩ := bind_ok_drop2 h
        cases o1 with
        | none => exact hostLinkMtuZero_take_general mem (hzr _) h
        | some _ =>
          obtain ⟨_, _, h⟩ := bind_ok_drop2 h
          obtain ⟨_, h⟩ := bind_ok_drop h
          obtain ⟨_, _, h⟩ := bind_ok_drop2 h
          obtain ⟨_, _, h⟩ := bind_ok_drop2 h
          obtain ⟨_, h⟩ := bind_ok_drop h
          apply ite_ok_fast h
          · intro h
            obtain ⟨_, _, _, h⟩ := bind_ok_drop3 h
            apply ite_ok_fast h
            · intro h
              iterate 12 (obtain ⟨_, h⟩ := bind_ok_drop h)
              apply ite_ok_fast h
              · intro h
                iterate 5 (obtain ⟨_, h⟩ := bind_ok_drop h)
                apply ite_ok_fast h
                · intro h
                  obtain ⟨_, h⟩ := bind_ok_drop h
                  obtain ⟨_, h⟩ := bind_ok_drop h
                  obtain ⟨_, _, h⟩ := bind_ok_drop2 h
                  obtain ⟨_, h⟩ := bind_ok_drop h
                  apply ite_ok_fast h
                  · intro h; exact hz_of_prod_ok h hz1
                  · intro h
                    iterate 10 (obtain ⟨_, h⟩ := bind_ok_drop h)
                    apply ite_ok_fast h
                    · intro h; exact hz_of_prod_ok h hz1
                    · intro h
                      obtain ⟨_, h⟩ := bind_ok_drop h
                      obtain ⟨_, _, h⟩ := bind_ok_drop2 h
                      obtain ⟨_, _, h⟩ := bind_ok_drop2 h
                      apply ite_ok_fast h <;> (intro h; exact hz_of_prod_ok h hz1)
                · intro h; exact hostLinkMtuZero_take_general mem (hzr _) h
              · intro h
                obtain ⟨_, h⟩ := bind_ok_drop h
                apply ite_ok_fast h
                · intro h
                  obtain ⟨_, h⟩ := bind_ok_drop h
                  obtain ⟨_, h⟩ := bind_ok_drop h
                  apply ite_ok_fast h
                  · intro h; exact hz_of_prod_ok h hz1
                  · intro h
                    iterate 6 (obtain ⟨_, h⟩ := bind_ok_drop h)
                    obtain ⟨_, _, h⟩ := bind_ok_drop2 h
                    obtain ⟨_, _, _, h⟩ := bind_ok_drop3 h
                    obtain ⟨_, h⟩ := bind_ok_drop h
                    obtain ⟨_, _, h⟩ := bind_ok_drop2 h
                    obtain ⟨_, _, h⟩ := bind_ok_drop2 h
                    apply ite_ok_fast h <;> (intro h; exact hz_of_prod_ok h hz1)
                · intro h; exact hostLinkMtuZero_take_general mem (hzr _) h
            · intro h; exact hostLinkMtuZero_take_general mem (hzr _) h
          · intro h; exact hostLinkMtuZero_take_general mem (hzr _) h
    · intro h; exact hostLinkMtuZero_take_general mem hz1 h
  · intro h; exact hostLinkMtuZero_take_general mem hz1 h

theorem hostLinkMtuZero_take_with_ce {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {arr : Arrived}
    (hz : HostLinkMtuZero s)
    (h : Tcp.take_with_ce mem s network bytes syns ce now = ok (arr, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.take_with_ce at h
  split at h
  · exact hostLinkMtuZero_take_general mem hz h
  · exact hostLinkMtuZero_take mem hz h

theorem hostLinkMtuZero_arrive {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {below : Bl}
    {a : fictionet_core.layer.Arrival Ab Rf}
    (hz : HostLinkMtuZero s)
    (h : (tcpTakes mem).arrive s now below = ok (a, s')) :
    HostLinkMtuZero s' := by
  change
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now below = ok (a, s') at h
  unfold
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
    at h
  cases below with
  | ProbeDue _ _ =>
    obtain ⟨⟨_, self1⟩, hclk, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
    exact hostLinkMtuZero_step_clock mem hz hclk
  | Upward u =>
    cases u with
    | Error _ _ =>
      obtain ⟨⟨_, self1⟩, hclk, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨self2, hrep, h⟩ := bind_ok_inv h
      obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
      exact hostLinkMtuZero_report mem (hostLinkMtuZero_step_clock mem hz hclk) hrep
    | Transport _ _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨netOpt, _, h⟩ := bind_ok_inv h
      cases netOpt with
      | none =>
        obtain ⟨⟨_, self1⟩, hclk, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
        exact hostLinkMtuZero_step_clock mem hz hclk
      | some _ =>
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, self1⟩, htk, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
            exact hostLinkMtuZero_take_with_ce mem hz htk
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, self1⟩, htk, h⟩ := bind_ok_inv h
            simp only [uncurry_apply_pair] at h
            obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
            exact hostLinkMtuZero_take mem hz htk
        · obtain ⟨⟨_, self1⟩, hclk, h⟩ := bind_ok_inv h
          simp only [uncurry_apply_pair] at h
          obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h); subst hs
          exact hostLinkMtuZero_step_clock mem hz hclk

/-- Formal independence: neither `TcpTopRel` nor `TcpTopInvPlus` restricts `s.link_mtu`,
so mutating `link_mtu` to `(1500#u32, 1500#u32)` preserves both invariants while falsifying
`HostLinkMtuZero`. Consequently, `HostLinkMtuZero` cannot be deduced from `TcpTopRel` or
`TcpTopInvPlus` alone and is instead carried inductively from `Tcp.new`. -/
theorem hostLinkMtuZero_not_implied_by_tcpTopInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hInv : TcpTopInvPlus mem laws config key s l h) :
    let s1500 : Tcp M Bf Rn Rw Ow := { s with link_mtu := (1500#u32, 1500#u32) }
    TcpTopInvPlus mem laws config key s1500 l h ∧
    TcpTopRel mem laws config key s1500 l h ∧
    ¬ HostLinkMtuZero s1500 := by
  rcases hInv with ⟨hKept, hClk, hQ, ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩, hNW, hOF⟩
  let hInv1500 : TcpTopInvPlus mem laws config key
      { s with link_mtu := (1500#u32, 1500#u32) } l h :=
    { kept := hKept
      clock_inv := { hClk with }
      host_queue := { hQ with }
      witness := ⟨cs, hR, ⟨{ hRows with }, hRec⟩, { hNB with }, { hDue with }⟩
      no_wire_close := hNW
      open_first := hOF }
  refine ⟨hInv1500, hInv1500.toRel, ?_⟩
  intro hz
  unfold HostLinkMtuZero at hz
  have h1 := congrArg (fun p : U32 × U32 => p.1.val) hz
  dsimp only at h1
  have hv1 : (1500#u32 : U32).val = 1500 := rfl
  have hv0 : (0#u32 : U32).val = 0 := rfl
  rw [hv1, hv0] at h1
  omega

/-- Inductive pairing of any candidate relation `Rel` with `HostLinkMtuZero`. -/
def WithHostLinkMtuZero {M Bf Rn Rw Ow : Type}
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  Rel s l h ∧ HostLinkMtuZero s

/-- Zero-edit `MeetsRfc` combinator threading `HostLinkMtuZero` from `Tcp.new` across
every `MeetsRfc` transition so `prepare` (and in particular `timerRowUnsent`) receives
both `hz : HostLinkMtuZero s` and `hz' : HostLinkMtuZero s'` without altering `TcpLayerTopInv`. -/
theorem meetsRfc_pair_hostLinkMtuZero {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (hInit : Rel s₀ [] [])
    (hKept : ∀ {s l h}, Rel s l h → HostLinkMtuZero s →
      Kept (tcpHostForm config.receive_bytes key) tcpReading l h)
    (hArrive : ∀ {s l h} (now : U64) (b : Bl), Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands tcpBack b a ∧
        ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen m r (fun _ _ => True) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why : Ur, True → ∃ s'' es', m.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ OwesPrepare m s now ∧
          r.controlOnly l (tcpReading.below (downs h) (.record b)) ∧
          ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))
    (hCall : ∀ {s l h} (now : U64) (q : HostQ), Rel s l h → HostLinkMtuZero s →
      let r := tcpHostForm config.receive_bytes key
      ∃ x s' es, (tcpHostApi mem).call s now q = ok (x, s') ∧
        Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))
    (hPull : ∀ {s l h} (now : U64), Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        ∀ x, p = .Up x → ∀ why : Ur, True → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    (hPrepare : ∀ {s l h} (now : U64), Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
        Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
        (∀ hd, o = some hd → HostLinkMtuZero s' →
          hd.len.val ≤ maxIpPayload ∧ True ∧
          OnTime r l es (r.clock l now) (r.clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
              out'.length = hd.len.val ∧
              Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
            Rel s'' (l ++ es ++ es') h ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
        (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
          ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
            (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
              ¬ r.Due (l ++ es) (r.clock l now)) ∧
            ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
              r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))))
    (hUnblocked : ∀ {s l h}, Rel s l h → HostLinkMtuZero s →
      ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧ Rel s' l h)
    (hWake : ∀ {s l h}, Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ w : U64, m.LayerInst.wake s = ok w ∧
        (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t))
    (hProgress :
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ (rank burst : Tcp M Bf Rn Rw Ow → Nat),
        (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
        (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
        (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
        (∀ {s l h} (now : U64) s' s'' (w : U64),
          Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
          m.pull s' now = ok (.Nothing, s'') →
          m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
          r.clock l now < w.val ∧
            ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
              (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
                (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                  m.pull s3 w = ok (.Nothing, s4)) ∨
                rank s3 < rank s')) ∧
        (∀ {s l h} (now : U64) hd s' out s'' out',
          Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
          out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
          burst s'' < burst s) ∧
        (∀ {s l h} (now : U64) hd s' f s'',
          Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
          m.LayerInst.unsent s' now f = ok s'' →
          burst s'' < burst s)) :
    WithHostLinkMtuZero Rel s₀ [] [] ∧
    MeetsRfc (tcpTakes mem) (tcpHostApi mem)
      (tcpHostForm config.receive_bytes key) tcpReading maxIpPayload tcpBack (fun _ _ => True)
      (WithHostLinkMtuZero Rel) := by
  refine ⟨⟨hInit, hostLinkMtuZero_new mem config arenas key start⟩, ?_⟩
  refine
    { kept := fun ⟨hr, hz⟩ => hKept hr hz
      arrive := fun now b ⟨hr, hz⟩ => by
        obtain ⟨a, s', ha, hh, hdisj⟩ := hArrive now b hr hz
        have hz' := hostLinkMtuZero_arrive mem hz ha
        rcases hdisj with ⟨es, hrel, hat, hon, hhe, hrf⟩ | ⟨hd, howes, hctrl, es, hrel, hat, hon⟩
        · refine ⟨a, s', ha, hh, Or.inl ⟨es, fun hne => ⟨hrel hne, hz'⟩, hat, hon, ?_, ?_⟩⟩
          · intro hheld
            obtain ⟨⟨s1, es1, hrel1, hr1, hat1, hon1⟩, ⟨o, hheldEq, hheldCases⟩⟩ := hhe hheld
            refine ⟨⟨s1, es1, hrel1, ⟨hr1, hostLinkMtuZero_release mem hz' hrel1⟩, hat1, hon1⟩,
              ⟨o, hheldEq, fun x hx => ?_⟩⟩
            obtain ⟨⟨s2, es2, hrel2, hr2, hat2, hon2⟩, hback⟩ := hheldCases x hx
            refine ⟨⟨s2, es2, hrel2, ⟨hr2, hostLinkMtuZero_release mem hz' hrel2⟩, hat2, hon2⟩, ?_⟩
            intro why hwhy
            obtain ⟨k, hkr, s3, es3, hrel3, hr3, hat3, hon3⟩ := hback why hwhy
            exact ⟨k, hkr, s3, es3, hrel3, ⟨hr3, hostLinkMtuZero_release mem hz' hrel3⟩, hat3, hon3⟩
          · intro x hup why hwhy
            obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hup why hwhy
            exact ⟨s'', es', href, ⟨hr'', hostLinkMtuZero_takes_refused mem hz' href⟩, hat', hon'⟩
        · exact ⟨a, s', ha, hh, Or.inr ⟨hd, howes, hctrl, es, ⟨hrel, hz'⟩, hat, hon⟩⟩
      call := fun now q _ ⟨hr, hz⟩ => by
        obtain ⟨x, s', es, hc, hr', hat, hon⟩ := hCall now q hr hz
        exact ⟨x, s', es, hc, ⟨hr', hostLinkMtuZero_api_call mem hz hc⟩, hat, hon⟩
      pull := fun now ⟨hr, hz⟩ => by
        obtain ⟨p, s', es, hp, hr', hat, hon, hrf⟩ := hPull now hr hz
        have hz' := hostLinkMtuZero_pull mem hz hp
        refine ⟨p, s', es, hp, ⟨hr', hz'⟩, hat, hon, ?_⟩
        intro x hup why hwhy
        obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hup why hwhy
        exact ⟨s'', es', href, ⟨hr'', hostLinkMtuZero_takes_refused mem hz' href⟩, hat', hon'⟩
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now ⟨hr, hz⟩ => by
        obtain ⟨o, s', es, hprep, hr', hat, hsome, hnone⟩ := hPrepare now hr hz
        have hz' := hostLinkMtuZero_prepare mem hz hprep
        refine ⟨o, s', es, hprep, ⟨hr', hz'⟩, hat, ?_, hnone⟩
        intro hd ho
        obtain ⟨hlen, hsz, hon, hemit, hunsent, hdef⟩ := hsome hd ho hz'
        refine ⟨hlen, hsz, hon, ?_, ?_, ?_⟩
        · intro out hout
          obtain ⟨s'', out', es', he, hlen', hr'', hat', hon'⟩ := hemit out hout
          exact ⟨s'', out', es', he, hlen', ⟨hr'', hostLinkMtuZero_emit mem hz' he⟩, hat', hon'⟩
        · intro f
          obtain ⟨s'', es', hu, hr'', hat', hon'⟩ := hunsent f
          exact ⟨s'', es', hu, ⟨hr'', hostLinkMtuZero_unsent mem (why := f) hz' hu⟩, hat', hon'⟩
        · obtain ⟨s'', es', hd', hr'', hat', hon'⟩ := hdef
          exact ⟨s'', es', hd', ⟨hr'', hostLinkMtuZero_deferred mem hz' hd'⟩, hat', hon'⟩
      unblocked := fun ⟨hr, hz⟩ => by
        obtain ⟨s', hu, hr'⟩ := hUnblocked hr hz
        exact ⟨s', hu, ⟨hr', hostLinkMtuZero_unblocked mem hz hu⟩⟩
      wake := fun ⟨hr, hz⟩ => hWake hr hz
      progress := by
        obtain ⟨rank, burst, p1, p2, p3, p4, p5, p6⟩ := hProgress
        exact ⟨rank, burst,
          fun now s' ⟨hr, _⟩ => p1 now s' hr,
          fun now s' ⟨hr, _⟩ => p2 now s' hr,
          fun now s' ⟨hr, _⟩ => p3 now s' hr,
          fun now s' s'' w ⟨hr, _⟩ => p4 now s' s'' w hr,
          fun now hd s' out s'' out' ⟨hr, _⟩ => p5 now hd s' out s'' out' hr,
          fun now hd s' f s'' ⟨hr, _⟩ => p6 now hd s' f s'' hr⟩ }

end HostLinkMtuZeroPreserved

/-! ## Section 2: `timer_resent_end` and `CallsEv.unsentSeg` Frame Equivalences -/

section UnsentEmitEquiv

/-- Restoring `send_cold.timer_resent_end` preserves `SentCorePreserved`. -/
theorem sentCorePreserved_with_timer_resent_end {B E : Type} {row after : conn.Conn B E}
    (hcore : SentCorePreserved row after) (v : U64) :
    SentCorePreserved row
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } } :=
  hcore.trans { SentCorePreserved.refl after with }

/-- Every `Part` of `TcpLayerTopFrame` is blind to `send_cold.timer_resent_end`. -/
theorem part_same_with_timer_resent_end {B E : Type} (after : conn.Conn B E) (v : U64)
    (p : Part) :
    p.Same after
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } } := by
  cases p <;> dsimp only [Part.Same] <;>
    repeat (first | exact rfl | exact le_refl _ | apply And.intro)

/-- `toHostLog` of `[CallsEv.unsentSeg ..]` is definitionally identical to
`toHostLog (emitCallsEvs .. emitAuxNil)`. -/
@[simp] theorem toHostLog_unsentSeg_eq_emitCallsEvs (nm : Nat) (pair : Pair Address)
    (t : Nat) (tx : Tx) (more : SendMore) (r : StackBoundary.SendRefusal) :
    toHostLog ([CallsEv.unsentSeg nm pair tx more r] : List (CallsEv Msg)) =
      toHostLog (emitCallsEvs nm pair t tx more emitAuxNil) := rfl

/-- `AckDeferredBelow` ignores a trailing `CallsEv.unsentSeg`. -/
theorem ackDeferredBelow_snoc_unsentSeg_iff {l : List (CallsEv Msg)}
    {nm nm0 : Nat} {pair : Pair Address} {tx : Tx} {more : SendMore}
    {r : StackBoundary.SendRefusal} {rx : Rx} :
    AckDeferredBelow (l ++ [CallsEv.unsentSeg nm pair tx more r]) nm0 rx ↔
      AckDeferredBelow l nm0 rx := by
  constructor
  · rintro ⟨t_def, hmem, h1, h2⟩
    rcases List.mem_append.mp hmem with hl | hr0
    · exact ⟨t_def, hl, h1, h2⟩
    · simp at hr0
  · exact TcpLayerTopRecoverable.ackDeferredBelow_append_right

/-- `AckDeferredBelow` ignores `emitCallsEvs .. emitAuxNil`. -/
theorem ackDeferredBelow_snoc_emitCallsEvs_iff {l : List (CallsEv Msg)}
    {nm nm0 : Nat} {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore} {rx : Rx} :
    AckDeferredBelow (l ++ emitCallsEvs nm pair t tx more emitAuxNil) nm0 rx ↔
      AckDeferredBelow l nm0 rx := by
  constructor
  · rintro ⟨t_def, hmem, h1, h2⟩
    rcases List.mem_append.mp hmem with hl | hr0
    · exact ⟨t_def, hl, h1, h2⟩
    · simp [emitCallsEvs, emitAuxNil, TcpLayerTopTimersRowEmit.emitTags] at hr0
  · exact TcpLayerTopRecoverable.ackDeferredBelow_append_right

/-- `RowMatchesInc` depends on the call log `l` only through `toHostLog l`. -/
theorem rowMatchesInc_of_toHostLog_eq {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l₁ l₂ : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hlog : toHostLog l₂ = toHostLog l₁)
    (hm : RowMatchesInc lwB lwE l₁ nm r inc) :
    RowMatchesInc lwB lwE l₂ nm r inc :=
  { hm with
    in_names := by rw [hlog]; exact hm.in_names
    listen_sync := fun hlis => by rw [hlog]; exact hm.listen_sync hlis
    syn_recv_listen_carried := fun a b c => by
      rw [hlog]; exact hm.syn_recv_listen_carried a b c }

/-- Transfer `RowMatchesInc` from `Layer.emit`'s `(after, emitCallsEvs .. emitAuxNil)`
to `Layer.unsent`'s `(row', [CallsEv.unsentSeg ..])`. -/
theorem rowMatchesInc_unsent_of_emit {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {after : conn.Conn Bf Rn} {v : U64}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hm : RowMatchesInc lwB lwE (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) nm after inc2) :
    RowMatchesInc lwB lwE (l' ++ [CallsEv.unsentSeg nm pair tx more refusal]) nm
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } } inc2 := by
  have hlog : toHostLog (l' ++ [CallsEv.unsentSeg nm pair tx more refusal]) =
      toHostLog (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) := by
    rw [toHostLog_append, toHostLog_append, toHostLog_unsentSeg_eq_emitCallsEvs]
  have hm1 := rowMatchesInc_of_toHostLog_eq hlog hm
  exact rowMatchesInc_row_step hm1 [] (fun p _ => part_same_with_timer_resent_end after v p)
    (fun f hf => by simp at hf)

/-- Transfer `ChangedRows` from `Layer.emit`'s post-state `(s_emit, after, evs_emit)` to
`Layer.unsent`'s post-state `(s'', row', [ev_unsent])`. -/
theorem changedRows_unsent_of_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {after : conn.Conn Bf Rn} {v : U64}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hslot'' : SlotSome mem s'' at_
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } })
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hrm_unsent : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      (slotRecordId at_ after)
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } } inc2)
    (hCR : ChangedRows mem laws config key s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } }
    ChangedRows mem laws config key s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  let row' : conn.Conn Bf Rn :=
    { after with incarnation.send_cold :=
      { after.incarnation.send_cold with timer_resent_end := v } }
  have hft' : HasFourTuple row'.state := hft
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hne_cl' : row'.state ≠ .Closed := hne_cl
  have hne_li' : row'.state ≠ .Listen := fun hl => by rw [hl] at hft'; exact hft'
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, _, w16⟩ := hCR.slot_wf
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _, _, _, hgen_pos⟩ := w16 hft
  refine
    { cold_mask_sound := hCR.cold_mask_sound
      live_no_reset := hCR.live_no_reset
      live_no_close_report := hCR.live_no_close_report
      est_fin_none := hCR.est_fin_none
      rx_shift_eq := hCR.rx_shift_eq
      retrans_limits_wf := hCR.retrans_limits_wf
      syn_una_iss_sync := hCR.syn_una_iss_sync
      ts_offset_sync := hCR.ts_offset_sync
      receive_shift_sync := hCR.receive_shift_sync
      pre_sync_clean := hCR.pre_sync_clean
      send_max_le_buf := hCR.send_max_le_buf
      reopen_no_syn_data := hCR.reopen_no_syn_data
      listen_start_clean := hCR.listen_start_clean
      all_syns_ws := hCR.all_syns_ws
      slot_wf := ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
        fun hl => absurd hl hne_li',
        fun _ => ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
          f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
          inc2, hgl, hrm_unsent, hgen_pos⟩⟩
      closed_inc_ended := fun hno =>
        False.elim (hno ⟨at_, row', hslot'', hne_cl', rfl, hrm_unsent⟩)
      reopen_saved_sync := fun _ => hCR.reopen_saved_sync hact_emit }

/-- Transfer `ChangedNotBefore` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedNotBefore_unsent_of_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {after : conn.Conn Bf Rn} {v : U64}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hclk_eq : s''.clock = s_emit.clock)
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hCNB : ChangedNotBefore mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } }
    ChangedNotBefore mem laws s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  exact
    { rto_floor := fun _ => hCNB.rto_floor hact_emit
      persist_floor := fun _ => hCNB.persist_floor hact_emit
      persist_at_una := fun _ => by rw [hclk_eq]; exact hCNB.persist_at_una hact_emit
      time_wait_exact := fun _ => hCNB.time_wait_exact hact_emit
      time_wait_only := hCNB.time_wait_only
      user_timeout_valid := hCNB.user_timeout_valid
      idle_positive_and_eligible := hCNB.idle_positive_and_eligible
      idle_deadlines_exact := hCNB.idle_deadlines_exact
      rtt_min_floor := hCNB.rtt_min_floor
      timers_wake_eq := hCNB.timers_wake_eq }

/-- Transfer `ChangedDue` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedDue_unsent_of_emit {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {after : conn.Conn Bf Rn} {v : U64}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hclk_eq : s''.clock = s_emit.clock)
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hCDue : ChangedDue mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } }
    ChangedDue mem laws s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  refine
    { owed_conn_replies := fun _ => hCDue.owed_conn_replies hact_emit
      active_open_syn_due := fun _ => by rw [hclk_eq]; exact hCDue.active_open_syn_due hact_emit
      ack_deadline_armed := fun idx rx _ hidx hna hno => by
        rw [hclk_eq]
        obtain ⟨hs1, hs2, hs3, hdisj⟩ := hCDue.ack_deadline_armed idx rx hact_emit hidx hna hno
        refine ⟨hs1, hs2, hs3, ?_⟩
        rcases hdisj with h1 | ⟨ha, hb, hc⟩ | h3
        · exact Or.inl h1
        · refine Or.inr (Or.inl ⟨ha, hb, ?_⟩)
          rcases hc with hdef | hle
          · exact Or.inl (ackDeferredBelow_snoc_unsentSeg_iff.mpr
              (ackDeferredBelow_snoc_emitCallsEvs_iff.mp hdef))
          · exact Or.inr hle
        · exact Or.inr (Or.inr h3)
      unacked_rto_armed := fun t0 _ => by rw [hclk_eq]; exact hCDue.unacked_rto_armed t0 hact_emit
      zwp_armed := fun b _ => by rw [hclk_eq]; exact hCDue.zwp_armed b hact_emit
      fin_queued_progress := fun _ => by rw [hclk_eq]; exact hCDue.fin_queued_progress hact_emit
      fin_queued_ready := fun _ => hCDue.fin_queued_ready hact_emit
      unsent_progress := fun _ => by rw [hclk_eq]; exact hCDue.unsent_progress hact_emit
      pending_reset_tracked := hCDue.pending_reset_tracked }

/-- `RowRecords` (`RowRecovery`, `RowReads`, `RowPathCong`, `RowSackCong`) is invariant
under restoring `send_cold.timer_resent_end`. -/
theorem rowRecords_with_timer_resent_end {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (after : conn.Conn Bf Rn) (v : U64) (inc : Inc Msg) :
    RowRecords lwE
      { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := v } } inc ↔
      RowRecords lwE after inc := by
  constructor <;> intro h
  · exact
      ⟨⟨h.1.newreno_sync, h.1.limited_sync, h.1.retrans_origin_sync,
        h.1.rto_sync, h.1.handoff_sync, h.1.syn_resent_timeout,
        h.1.karn_before, h.1.rto_est_sync, h.1.last_send_sync, h.1.karn_after⟩,
       { ka_off_probes := h.2.1.ka_off_probes
         tw_probes_zero := h.2.1.tw_probes_zero
         ecn_off_quiet := h.2.1.ecn_off_quiet
         ecn_may_mark := h.2.1.ecn_may_mark
         tw_no_handoff := h.2.1.tw_no_handoff
         challenge_sync := h.2.1.challenge_sync
         syn_sent := fun hss => { h.2.1.syn_sent hss with }
         probe_sync := h.2.1.probe_sync
         crossing_taken := h.2.1.crossing_taken
         crossing_awaited := h.2.1.crossing_awaited
         unsent_wnd := h.2.1.unsent_wnd
         unsent_crossing := h.2.1.unsent_crossing
         awaited_syns := h.2.1.awaited_syns
         reopened_settled := h.2.1.reopened_settled
         fin_ack_owed := h.2.1.fin_ack_owed
         awaited_fresh := h.2.1.awaited_fresh
         synrecv_max := h.2.1.synrecv_max
<<<<<<< HEAD
<<<<<<< HEAD
<<<<<<< HEAD
         awaited_open := h.2.1.awaited_open
         awaited_quiet := h.2.1.awaited_quiet },
=======
         syn_unseen := h.2.1.syn_unseen
         synack_head := h.2.1.synack_head },
>>>>>>> rebuild/claude-tcp-16-close-go
=======
         shift_off := h.2.1.shift_off },
>>>>>>> rebuild/claude-tcp-16-peerfin-leaf
=======
         closing_no_text := h.2.1.closing_no_text },
>>>>>>> rebuild/claude-tcp-16-idle-restart
       ⟨h.2.2.1.path_sync, h.2.2.1.mss_path, h.2.2.1.path_floor⟩,
       ⟨h.2.2.2.sack_board⟩⟩
  · exact
      ⟨⟨h.1.newreno_sync, h.1.limited_sync, h.1.retrans_origin_sync,
        h.1.rto_sync, h.1.handoff_sync, h.1.syn_resent_timeout,
        h.1.karn_before, h.1.rto_est_sync, h.1.last_send_sync, h.1.karn_after⟩,
       { ka_off_probes := h.2.1.ka_off_probes
         tw_probes_zero := h.2.1.tw_probes_zero
         ecn_off_quiet := h.2.1.ecn_off_quiet
         ecn_may_mark := h.2.1.ecn_may_mark
         tw_no_handoff := h.2.1.tw_no_handoff
         challenge_sync := h.2.1.challenge_sync
         syn_sent := fun hss => { h.2.1.syn_sent hss with }
         probe_sync := h.2.1.probe_sync
         crossing_taken := h.2.1.crossing_taken
         crossing_awaited := h.2.1.crossing_awaited
         unsent_wnd := h.2.1.unsent_wnd
         unsent_crossing := h.2.1.unsent_crossing
         awaited_syns := h.2.1.awaited_syns
         reopened_settled := h.2.1.reopened_settled
         fin_ack_owed := h.2.1.fin_ack_owed
         awaited_fresh := h.2.1.awaited_fresh
         synrecv_max := h.2.1.synrecv_max
<<<<<<< HEAD
<<<<<<< HEAD
<<<<<<< HEAD
         awaited_open := h.2.1.awaited_open
         awaited_quiet := h.2.1.awaited_quiet },
=======
         syn_unseen := h.2.1.syn_unseen
         synack_head := h.2.1.synack_head },
>>>>>>> rebuild/claude-tcp-16-close-go
=======
         shift_off := h.2.1.shift_off },
>>>>>>> rebuild/claude-tcp-16-peerfin-leaf
=======
         closing_no_text := h.2.1.closing_no_text },
>>>>>>> rebuild/claude-tcp-16-idle-restart
       ⟨h.2.2.1.path_sync, h.2.2.1.mss_path, h.2.2.1.path_floor⟩,
       ⟨h.2.2.2.sack_board⟩⟩

/-- Full `RecordsInv` preservation across a single-slot `Layer.unsent` `SlotStep`
(`row' = { after with incarnation.send_cold := { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } }`),
discharging `RowPathCong` and `RowSackCong` unconditionally and reducing `RowRecovery`,
`RowReads`, and `ReopenKept` on `row'` to `after`. -/
theorem recordsInv_after_unsent {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row after row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {tx : Tx} {more : SendMore}
    (hrow' : row' = { after with incarnation.send_cold :=
      { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } })
    (H : SlotStep mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv laws s' cs)
    (hcore : SentCorePreserved row after)
    (hpm : after.send_cold.path_mss = row.send_cold.path_mss)
    (hcm : after.congestion.mss = row.congestion.mss)
    (hrec_new : RowRecovery row inc →
      RowRecovery after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hrd_new : RowReads row inc →
      RowReads after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hkept : ReopenKept row after) :
    RecordsInv laws s'' cs' := by
  subst hrow'
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
    rw [H.cs_nm]; simp
  obtain ⟨hrec0, hrd0, hp0, hs0⟩ := (hold at_ row H.slot).last inc hlast
  have hrec_after : RowRecords (runsLaw laws) after (Inc.appendOwn inc [.entry (.sent tx more)]) :=
    ⟨hrec_new hrec0, hrd_new hrd0,
      rowPathCong_after_emit hp0 hcore hpm hcm,
      rowSackCong_after_emit hs0 hcore⟩
  exact recordsInv_after H hold
    ((rowRecords_with_timer_resent_end after row.send_cold.timer_resent_end _).mpr hrec_after)
    hkept

/-- Unconditional `RecordsInv` preservation when `Layer.unsent` runs on `.Nothing` or
`.Reset` (leaving `s''.rows = s'.rows` and `cs` unchanged). -/
theorem recordsInv_unsent_non_row {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {now : U64} {f : Nr}
    (hnot_row : ∀ at_, s'.prepared ≠ .Row at_)
    (hu : (tcpTakes mem).LayerInst.unsent s' now f = ok s'')
    (hold : RecordsInv laws s' cs) :
    RecordsInv laws s'' cs := by
  change Tcp.refused_chosen mem s' now = ok s'' at hu
  unfold Tcp.refused_chosen at hu
  have hunsent_ch : Tcp.unsent_chosen mem s' now = ok s'' := by
    cases hp : s'.prepared with
    | Nothing => rw [hp] at hu; exact hu
    | Reset => rw [hp] at hu; exact hu
    | Row at_ => exact absurd hp (hnot_row at_)
  unfold Tcp.unsent_chosen at hunsent_ch
  obtain ⟨⟨_, s1⟩, hclk, hunsent_ch⟩ := bind_ok_inv hunsent_ch
  simp only [uncurry_apply_pair] at hunsent_ch
  have hs1_rows : s1.rows = s'.rows ∧ s1.prepared = s'.prepared := by
    rw [step_clock_eq] at hclk
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hclk)
    unfold stepped
    split <;> exact ⟨rfl, rfl⟩
  have hs''_rows : s''.rows = s'.rows := by
    cases hp1 : s1.prepared with
    | Nothing =>
      rw [hp1] at hunsent_ch
      obtain rfl := ok_inj hunsent_ch
      exact hs1_rows.1
    | Reset =>
      rw [hp1] at hunsent_ch
      obtain ⟨⟨_, s2⟩, htk, hunsent_ch⟩ := bind_ok_inv hunsent_ch
      simp only [uncurry_apply_pair] at hunsent_ch
      obtain rfl := ok_inj hunsent_ch
      unfold Tcp.take_owed at htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      obtain ⟨_, _, htk⟩ := bind_ok_inv htk
      simp only [lift, bind_ok] at htk
      split at htk <;>
        (obtain ⟨_, hs2⟩ := Prod.mk.inj (ok_inj htk); subst hs2; exact hs1_rows.1)
    | Row at_ =>
      exact absurd (hs1_rows.2.symm.trans hp1) (hnot_row at_)
  intro i r hs
  have hs' : SlotSome mem s' i r := by
    obtain ⟨c, hc, hb, hr⟩ := hs
    exact ⟨c, hs''_rows ▸ hc, hb, hs''_rows ▸ hr⟩
  exact hold i r hs'

end UnsentEmitEquiv

/-! ## Section 3: `ValidTraceUntimed` Readback, `UnsentSentCond` Producer, and `timer_row_unsent` -/

section UnsentCondAndTimerRowUnsent

/-- Extract `rq.tos = tos` and `rq.hop_limit = hop` from `send_of_with`. -/
theorem send_of_with_tos_hop {net : fictionet_proto_tcp.segment.Network}
    {len : Usize} {tos : U8} {hop : Option U8}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit}
    (h : send_of_with net len tos hop = ok rq) :
    rq.tos = tos ∧ rq.hop_limit = hop := by
  unfold send_of_with at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  exact ⟨rfl, rfl⟩

/-- Extract `SendOk` and all 7 conjuncts of `UnsentSentCond.valid_extra` directly from
`ValidTraceUntimed` on `p ++ [.sent tx]`. -/
theorem sendOk_and_validExtra_of_validTraceUntimed
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {a : Agreed} {p : List Event} {tx : Tx}
    (hvu : ValidTraceUntimed (tcpLocalConfigOf rb) key net 0 a (p ++ [.sent tx])) :
    SendOk net (tcpLocalConfigOf rb key) a p tx ∧
    ((∀ cap, (tcpLocalConfigOf rb key).maxSndWndCap = some cap →
        (sndState a (p ++ [.sent tx])).maxWnd ≤ cap ∧ cap ≤ 65535 * 2 ^ maxShift) ∧
     ((txs (p ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
        TsClockOk (tcpLocalConfigOf rb key).clock 0 (bytesSent (p ++ [.sent tx])) mslMs) ∧
     (!(ourSyns (p ++ [.sent tx])).isEmpty = true →
        IsnClockOk (tcpLocalConfigOf rb key).isnClock 0 ∧
          IsnKeyedOk (tcpLocalConfigOf rb)) ∧
     (bareAck a p tx.seg = true → windowUpdate a p tx.seg = false →
        0 < (ackAllowance a p).1) ∧
     AgreedOk net.version (tcpLocalConfigOf rb key).rcvShiftWanted (p ++ [.sent tx]) a ∧
     ¬ (lastAck a p = true ∧ ourFinAcked a p = true) ∧
     ¬ (timeWait a p = true ∧ twAnchor a p + 2 * mslMs ≤ tx.t)) := by
  rcases hvu with ⟨_, _, _, hCap, _, _, _, hTs, hIsn, hAckCnt, hEvs⟩
  have hmem : (p, Event.sent tx) ∈ withPrefix (p ++ [.sent tx]) := by
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc]
    simp
  have hack_allow := hAckCnt.2 (p, .sent tx) hmem
  have hev := hEvs (p, .sent tx) hmem
  obtain ⟨hag, _, _, _, hla, htw, hsend⟩ := hev
  refine ⟨hsend, hCap, hTs, hIsn, hack_allow, hag, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨_, hc⟩ := hla h1 h2
    cases hc
  · rintro ⟨h1, h2⟩
    obtain ⟨_, hc⟩ := htw h1 h2
    cases hc

/-- Discharge `UnsentSentCond.ack_deadlines_live` unconditionally from
`Recoverable (l ++ es) s'.clock.val` (via `ackDeadlines_and_live_of_rel_recoverable`). -/
theorem ackDeadlinesLive_of_recoverable {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {init : List (Inc Msg)} {l es : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {tx : Tx} {more : SendMore} {f : Nr}
    (hci : ClockInv mem laws config.receive_bytes key s' (l ++ es))
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs)
    (hRows : RowsInv mem laws config key s' cs (l ++ es))
    (hslot : SlotSome mem s' at_ row)
    (hlive : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (htx_t : tx.t = s'.clock.val)
    (hclk'' : s''.clock = s'.clock)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es) s'.clock.val) :
    let ev : CallsEv Msg :=
      CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
    ∀ idx r, inc2.proto[idx]? = some (.received r) →
      needsAck inc2.agreed (inc2.proto.take idx) r = true →
      r.t + ackDelayMs ≤ s''.clock.val →
      (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
        tx0.t < r.t + ackDelayMs ∧
        acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
      AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r := by
  dsimp only
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair tx more (tcpIpRefusalOf f)
  have hne_cl : row.state ≠ .Closed := fun hc => by rw [hc] at hlive; exact hlive
  have hgl : (cs nm).getLast? = some inc := by rw [hcs_nm]; simp
  have hact0 : ActiveRowInc mem laws s' cs (l ++ es) at_ row inc :=
    ⟨hslot, hne_cl, hgl, hrm0⟩
  obtain ⟨hack_all, _, hlive_dl⟩ :=
    TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
      hci hR hRows (le_refl s'.clock.val) hrec
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hack0 : AckDeadlinesOkCalls (l ++ es) nm inc.agreed inc.proto :=
    hack_all nm hrm0.in_names inc hinc_mem
  have hproto2 : (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] :=
    (appendOwn_proto inc [.entry (.sent tx more)]).trans rfl
  have hag2 : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  refine ⟨?_, ?_⟩
  · rw [hag2, hproto2]
    exact TcpLayerTopCloseHelpers.ackDeadlines_snoc_nonrx_at_t (es := [ev])
      hack0 (hlive_dl at_ row inc hact0)
      (fun e he rx => by simp only [List.mem_singleton] at he; subst he; intro hc; cases hc)
      (fun e he => by simp only [List.mem_singleton] at he; subst he; exact htx_t)
  · intro idx r hidx hna hdue
    rw [hproto2] at hidx
    rw [hag2, hproto2] at hna ⊢
    rw [hclk''] at hdue
    have hlt : idx < inc.proto.length := by
      by_contra hge
      rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hidx
      cases hsub : idx - inc.proto.length with
      | zero => rw [hsub] at hidx; simp at hidx
      | succ n => rw [hsub] at hidx; simp at hidx
    rw [List.getElem?_append_left hlt] at hidx
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hna ⊢
    rcases hlive_dl at_ row inc hact0 idx r hidx hna with
      ⟨k, tx0, hik, hk, htime, hacks⟩ | hlt_clk | hdef
    · rcases htime with hkt | hdef
      · have hk_lt : k < inc.proto.length := (List.getElem?_eq_some_iff.mp hk).1
        exact Or.inl ⟨k, tx0, hik, by simp; omega,
          by rw [List.getElem?_append_left hk_lt]; exact hk, hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · omega
    · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)

/-- Producer of `TcpLayerTopTimersRowUnsent.UnsentSentCond` from `RowEmitResidual` and
`Recoverable (l ++ es) s'.clock.val`. -/
def unsentSentCond_of_emitResidual_and_recoverable {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitResidual mem laws config key)
    {s s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = Prepared.Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hrec : (tcpHostForm config.receive_bytes key).Recoverable (l ++ es) s'.clock.val)
    {row after row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    {init : List (Inc Msg)} {inc : Inc Msg} {out : Slice U8} {out' : Slice U8}
    {seg : Segment} {tos : U8} {hop : Option U8} {f : Nr}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs)
    (hRows : RowsInv mem laws config key s' cs (l ++ es))
    (hNB : NotBeforeInv mem laws s' cs (l ++ es))
    (hDue : DueInv mem laws s' cs (l ++ es))
    (hslot : SlotSome mem s' at_ row)
    (hready : PreparedRowReady
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hrq : send_of_with row.ends.network hd.len tos hop = ok hd.requested)
    (hwr : output.Conn.write
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (henc : Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.recv.next.val)
    (hdlen : seg.data.length = s'.built.plan.text.val)
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hsent : output.Conn.sent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (effNow s' now) = ok after)
    (hslot' : SlotSome mem s'' at_ row')
    (hrow'_eq : row' = { after with incarnation.send_cold :=
      { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } })
    (hclk'' : s''.clock = effNow s' now)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc) :
    UnsentSentCond mem laws config key s' s'' cs init l es now at_ row row' inc out' seg tos hop f :=
  let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx0 : Tx :=
    { t := (effNow s' now).val
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((tos.val % 4 == 2) || (tos.val % 4 == 1))
      dontFragment := true
      loc := loc }
  let more0 := rowSendMore row inc.pair
  have hprops :
      more0.diffserv = tos.val / 4 ∧
      (∀ v, hop = some v → v.val = more0.ttl) ∧
      (tx0.seg.header.srcPort = UInt16.ofNat row.ends.local_port.val ∧
        tx0.seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val) ∧
      tx0.seg.header.flags.rst = false ∧
      (∀ net, network inc.pair = some net →
        SendOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto tx0) ∧
      (∀ net, network inc.pair = some net →
        (∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap →
          (sndState inc.agreed (inc.proto ++ [.sent tx0])).maxWnd ≤ cap ∧
            cap ≤ 65535 * 2 ^ maxShift) ∧
        ((txs (inc.proto ++ [.sent tx0])).any
            (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
          TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
            (bytesSent (inc.proto ++ [.sent tx0])) mslMs) ∧
        (!(ourSyns (inc.proto ++ [.sent tx0])).isEmpty = true →
          IsnClockOk (tcpLocalConfigOf config.receive_bytes key).isnClock 0 ∧
            IsnKeyedOk (tcpLocalConfigOf config.receive_bytes)) ∧
        (bareAck inc.agreed inc.proto tx0.seg = true →
          windowUpdate inc.agreed inc.proto tx0.seg = false →
          0 < (ackAllowance inc.agreed inc.proto).1) ∧
        AgreedOk net.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
          (inc.proto ++ [.sent tx0]) inc.agreed ∧
        ¬ (lastAck inc.agreed inc.proto = true ∧
            ourFinAcked inc.agreed inc.proto = true) ∧
        ¬ (timeWait inc.agreed inc.proto = true ∧
            twAnchor inc.agreed inc.proto + 2 * mslMs ≤ tx0.t)) ∧
      (∀ net, network inc.pair = some net →
        SentEndpointObl net (tcpLocalConfigOf config.receive_bytes key)
          tcpEndpointConfig inc.agreed (entries inc.log) tx0 more0) ∧
      (tx0.seg.isSynAck = true → passiveOpen inc.proto = true →
        ∀ syn, peerInitialSyn inc.proto = some syn →
          (!tx0.seg.tsValues.isEmpty) =
            (match (txs inc.proto).find? (fun tx1 => tx1.seg.isSynAck) with
            | some first => !first.seg.tsValues.isEmpty
            | none => passiveSynOffer inc.agreed (entries inc.log)
                inc.start.isReopened && !syn.tsValues.isEmpty)) ∧
      IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
        (init ++ [Inc.appendOwn inc [.entry (.sent tx0 more0)]]) ∧
      (let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx0 more0 (tcpIpRefusalOf f)
       let inc2 := Inc.appendOwn inc [.entry (.sent tx0 more0)]
       let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
       ChangedRows mem laws config key s'' cs' (l ++ es ++ [ev]) at_ row' inc2 ∧
       ChangedNotBefore mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2 ∧
       ChangedDue mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2) ∧
      (let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx0 more0 (tcpIpRefusalOf f)
       let inc2 := Inc.appendOwn inc [.entry (.sent tx0 more0)]
       AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
       ∀ idx r, inc2.proto[idx]? = some (.received r) →
         needsAck inc2.agreed (inc2.proto.take idx) r = true →
         r.t + ackDelayMs ≤ s''.clock.val →
         (∃ k tx1, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx1) ∧
           tx1.t < r.t + ackDelayMs ∧
           acksRx inc2.agreed (inc2.proto.take idx) r tx1 = true) ∨
         AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r) := by
    obtain ⟨row0, hslot0, _, hfinOk0, hspan0, _, heff_eq, hrow_now0,
      tos0, _, hsend0, htos_div0⟩ :=
      prepare_row_origin_spec now hd at_ rel prep selected rel'
    have ⟨_, _, _, hr0_at⟩ := hslot0
    have ⟨_, _, _, hr_at⟩ := hslot
    have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
    subst row0
    have hreq_th := send_of_with_tos_hop hrq
    have hreq_th0 := send_of_with_tos_hop hsend0
    have htos_eq : tos = tos0 := hreq_th.1.symm.trans hreq_th0.1
    have hhop_eq : hop = row.settings.hop_limit := hreq_th.2.symm.trans hreq_th0.2
    let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
      (by rw [List.length_replicate]; scalar_tac)
    have hout0 : out0.length = hd.len.val := by
      show out0.val.length = hd.len.val
      simp [out0]
    obtain ⟨s_emit, _, row_e, after_e, _, _, hslot_e, hslot_emit, hcnt_emit, hother_emit,
      _, hsent_e, hcore_e, hs_emit_clk, _, _, _, _, _, _, hs_emit_ro, hs_emit_ao, _, _⟩ :=
      emit_row_exec_spec now hd at_ out0 rel prep selected rel' hout0
    have ⟨_, _, _, hre_at⟩ := hslot_e
    have hrowe_eq : row_e = row := Option.some.inj (ok_inj (hre_at.symm.trans hr_at))
    subst row_e
    have hsent' : output.Conn.sent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok after := by
      rwa [← heff_eq]
    have hclk''' : s''.clock = s'.clock := hclk''.trans heff_eq
    have hafter_eq : after_e = after := ok_inj (hsent_e.symm.trans hsent')
    subst after_e
    have hstep := res.step hR hRows hNB hDue hslot hslot_emit hcnt_emit hother_emit
      hs_emit_clk hs_emit_ro hs_emit_ao hready hfinOk0 hspan0 hrow_now0 hwr hsent' hcore_e
      hcs_nm hmatch0 henc hseq hack hdlen hsyn hfin ⟨_, rel'⟩ ⟨_, _, prep⟩ selected
    have hpair_eq := hmatch0.pair_eq hready.live
    have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
        row.send_buffer.storage = ok st :=
      ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
    obtain ⟨hsrcPort, hdstPort, hrst_bit⟩ :=
      emit_ports_from_pair
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s'.built hd.len out out' seg inc.pair hready hspan0 hbuf hpair_eq hwr henc
    have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstep.no_rst_bit
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc }
    have htx0_eq : tx0 = tx := by
      dsimp only [tx0, tx]
      rw [heff_eq, hreq_th.1]
    have hproto_snoc : proj (entries inc.log ++ [Entry.sent tx more0]) = inc.proto ++ [.sent tx] := by
      change proj (entries inc.log ++ [Entry.sent tx more0]) = proj (entries inc.log) ++ [.sent tx]
      rw [TcpLayerTopDataRfc.proj_append]
      rfl
    have hvu_proto : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
        (rowNet row.ends.network) 0 inc.agreed (inc.proto ++ [.sent tx]) := by
      rw [← hproto_snoc]
      exact hstep.valid_sent
    obtain ⟨hsend_ok, hvalid_extra⟩ := sendOk_and_validExtra_of_validTraceUntimed hvu_proto
    have hnet_eq_of : ∀ net, network inc.pair = some net → net = rowNet row.ends.network := by
      intro net hnet
      rw [← hpair_eq] at hnet
      cases hn : row.ends.network <;> simp [endsToPair, tcpToAddr, network, rowNet, hn] at hnet ⊢ <;>
        exact hnet.symm
    let nm := slotRecordId at_ row
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more0)]
    let cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc [.entry (.sent tx more0)]
    have hcs'_eq : (fun n => if n = nm then init ++ [inc2] else cs n) = cs' := by
      funext n
      by_cases hn : n = nm
      · subst hn
        simp [cs', TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany, inc2]
        cases inc; rfl
      · simp [cs', TcpLayerTopTimersTickReads.csAppend, hn]
    have hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
        ((l ++ es) ++ emitCallsEvs nm inc.pair s'.clock.val tx more0 emitAuxNil)
        nm after inc2 :=
      rowMatchesInc_after_emit hRows hslot hmatch0 hcore_e hstep.touched_holds
    obtain ⟨hCR_e, hCNB_e, hCDue_e⟩ := hstep.post_slot hrm_emit
    have hft_after : HasFourTuple after.state := hcore_e.hasFourTuple_iff.mpr hready.live
    have hrec_id_after : slotRecordId at_ after = nm := by
      simp only [nm, slotRecordId, hcore_e.generation_eq]
    have hgl_after : (cs' (slotRecordId at_ after)).getLast? = some inc2 := by
      rw [hrec_id_after, ← hcs'_eq]; simp
    have hrm_emit' : RowMatchesInc (bufLaw laws) (runsLaw laws)
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair s'.clock.val tx more0 emitAuxNil)
        (slotRecordId at_ after) after inc2 := by
      simpa only [hrec_id_after] using hrm_emit
    have hrm_unsent' : RowMatchesInc (bufLaw laws) (runsLaw laws)
        ((l ++ es) ++ [CallsEv.unsentSeg (slotRecordId at_ after) inc.pair tx more0 (tcpIpRefusalOf f)])
        (slotRecordId at_ after)
        { after with incarnation.send_cold :=
          { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } }
        inc2 :=
      rowMatchesInc_unsent_of_emit hrm_emit'
    have hCR_e' : ChangedRows mem laws config key s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair s'.clock.val tx more0 emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCR_e
    have hCNB_e' : ChangedNotBefore mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair s'.clock.val tx more0 emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCNB_e
    have hCDue_e' : ChangedDue mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair s'.clock.val tx more0 emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCDue_e
    have hslot'_subst : SlotSome mem s'' at_
        { after with incarnation.send_cold :=
          { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } } := by
      rwa [← hrow'_eq]
    have hCR_u := changedRows_unsent_of_emit hslot_emit hslot'_subst hft_after hgl_after
      hrm_emit' hrm_unsent' hCR_e'
    have hCNB_u := changedNotBefore_unsent_of_emit (refusal := tcpIpRefusalOf f)
      (v := row.send_cold.timer_resent_end) hslot_emit (hclk'''.trans hs_emit_clk.symm)
      hft_after hgl_after hrm_emit' hCNB_e'
    have hCDue_u := changedDue_unsent_of_emit (refusal := tcpIpRefusalOf f)
      (v := row.send_cold.timer_resent_end) hslot_emit (hclk'''.trans hs_emit_clk.symm)
      hft_after hgl_after hrm_emit' hCDue_e'
    refine ⟨?_, ?_, ?_, hno_rst, ?_, ?_, ?_, hstep.syn_ack_ts, ?_, ?_, ?_⟩
    · show row.settings.tos.val / 4 = tos.val / 4
      rw [htos_eq, htos_div0]
    · intro v hv
      have hv' : row.settings.hop_limit = some v := hhop_eq.symm.trans hv
      simp only [more0, rowSendMore, hv']
    · have hp : (inc.pair.localSocket.port, inc.pair.remoteSocket.port) =
          (UInt16.ofNat row.ends.local_port.val, UInt16.ofNat row.ends.remote_port.val) := by
        rw [← hpair_eq]; rfl
      exact ⟨hsrcPort.trans (Prod.mk.inj hp).1, hdstPort.trans (Prod.mk.inj hp).2⟩
    · intro net hnet
      rw [htx0_eq, hnet_eq_of net hnet]
      exact hsend_ok
    · intro net hnet
      rw [htx0_eq, hnet_eq_of net hnet]
      exact hvalid_extra
    · intro net hnet
      rw [htx0_eq, hnet_eq_of net hnet]
      exact hstep.sent_obl
    · rw [htx0_eq]
      exact hstep.reopens_ok
    · dsimp only
      rw [htx0_eq, hcs'_eq, ← hrow'_eq] at *
      exact ⟨by simpa only [nm, hrec_id_after, List.append_assoc] using hCR_u,
        by simpa only [nm, hrec_id_after, List.append_assoc] using hCNB_u,
        by simpa only [nm, hrec_id_after, List.append_assoc] using hCDue_u⟩
    · dsimp only
      rw [htx0_eq]
      exact ackDeadlinesLive_of_recoverable rel'.clock_inv hR hRows hslot hready.live
        hcs_nm hmatch0 rfl hclk''' hrec
  { tx := tx0
    more := more0
    t_eq := rfl
    bytes_eq := rfl
    seg_eq := rfl
    ect_eq := rfl
    df_eq := rfl
    ds_eq := hprops.1
    ttl_eq := hprops.2.1
    ports_eq := hprops.2.2.1
    no_rst := hprops.2.2.2.1
    send_ok := hprops.2.2.2.2.1
    valid_extra := hprops.2.2.2.2.2.1
    sent_obl := hprops.2.2.2.2.2.2.1
    timestamp_ok := hprops.2.2.2.2.2.2.2.1
    reopen_ok := hprops.2.2.2.2.2.2.2.2.1
    changed_rows := hprops.2.2.2.2.2.2.2.2.2.1.1
    changed_nb := hprops.2.2.2.2.2.2.2.2.2.1.2.1
    changed_due := hprops.2.2.2.2.2.2.2.2.2.1.2.2
    ack_deadlines_live := hprops.2.2.2.2.2.2.2.2.2.2 }

/-- Direct `timerRowUnsent` discharge from `RowEmitResidual` and `HostLinkMtuZero s'`
(matching `TcpLayerTopAssemblyDischarges.prepareStep_live`'s `timerRowUnsent` binder with
`HostLinkMtuZero s'`, and eliminating any `Recoverable` premise outside `OnTime` via
`TcpLayerTopCloseHelpers.onTime_of_close_abort_step`). -/
theorem timer_row_unsent_of_emitResidual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitResidual mem laws config key)
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hz : HostLinkMtuZero s')
    (f : Nr) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
      TcpTopRel mem laws config key s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  obtain ⟨row0, hslot0, ready0, hfinOk0, hspan0, _, heff_eq, hrow_now0,
    tos, _, hsend, htos_div⟩ :=
    prepare_row_origin_spec now hd at_ rel prep selected rel'
  let out0 : Slice U8 := Slice.from (List.replicate hd.len.val 0#u8)
    (by rw [List.length_replicate]; scalar_tac)
  have hout0 : out0.length = hd.len.val := by
    show out0.val.length = hd.len.val
    simp [out0]
  obtain ⟨s_emit, out', row, after, _, hout'_len, hslot, hslot_emit, hcnt_emit, hother_emit,
    hwr, hsent, hcore_after, hs_emit_clk, _, _, _, _, _, _, hs_emit_ro, hs_emit_ao, _, _⟩ :=
    emit_row_exec_spec now hd at_ out0 rel prep selected rel' hout0
  have ⟨_, _, _, hr0_at⟩ := hslot0
  have ⟨cnt, hcnt, hat_lt, hr_at⟩ := hslot
  have hrow0_eq : row0 = row := Option.some.inj (ok_inj (hr0_at.symm.trans hr_at))
  subst row0
  -- Execute `(tcpTakes mem).LayerInst.unsent s' now f` via `refused_chosen_row_eq_unsent_chosen`.
  obtain ⟨t_ref, ht_row, ht_cnt, heq_unsent⟩ :=
    refused_chosen_row_eq_unsent_chosen mem laws.rows hz selected hr_at (now := now)
  let s_ref : Tcp M Bf Rn Rw Ow := { s' with rows := t_ref }
  have hstep_ref : stepped s_ref now = s_ref := by
    unfold stepped
    split
    · rename_i hgt
      have hgt_v : s'.clock.val < now.val := hgt
      have hev := congrArg UScalar.val heff_eq
      rw [effNow_val] at hev; omega
    · rfl
  obtain ⟨o_mut, back, hread_mut, hmut⟩ := laws.rows.1 t_ref at_
  rw [ht_row at_, hr_at] at hread_mut
  obtain rfl := (ok_inj hread_mut).symm
  let row' : conn.Conn Bf Rn :=
    { after with incarnation.send_cold :=
      { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } }
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 t_ref at_ row back hmut row'
  have hat_add : at_.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := cnt.hBounds
    rw [UScalar.max_def]
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]; omega
  obtain ⟨next_turn, hnext_turn, _⟩ :=
    ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) hat_add)
  have hcnt_t_back : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back (some row')) =
      ok cnt := hcnt_back.trans (ht_cnt.trans hcnt)
  let turn' : Usize := if next_turn < cnt then next_turn else 0#usize
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back (some row'), turn := turn', prepared := .Nothing }
  have hunsent : (tcpTakes mem).LayerInst.unsent s' now f = ok s'' := by
    change Tcp.refused_chosen mem s' now = ok s''
    rw [heq_unsent]
    unfold Tcp.unsent_chosen
    rw [step_clock_eq mem s_ref now, bind_ok]
    simp only [uncurry_apply_pair, hstep_ref]
    have hprep_ref : s_ref.prepared = .Row at_ := selected
    have hrows_ref : s_ref.rows = t_ref := rfl
    have heff_ref : effNow s_ref now = effNow s' now := rfl
    have hbuilt_ref : s_ref.built = s'.built := rfl
    have hrow'_eta : ({ after with incarnation := { after.incarnation with send_cold :=
        { after.incarnation.send_cold with timer_resent_end :=
          row.incarnation.send_cold.timer_resent_end } } } : conn.Conn Bf Rn) = row' := rfl
    change (match s_ref.prepared with | _ => _) = _
    rw [hprep_ref]
    simp only [hrows_ref, hmut, bind_ok, uncurry_apply_pair, hbuilt_ref, heff_ref, heff_eq, hsent]
    simp only [hrow'_eta, hnext_turn, hcnt_t_back, bind_ok]
    dsimp only [s_ref, s'', turn']
    split <;> rfl
  have hr''_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows at_ = ok (some row') := by
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) at_ = ok (some row')
    rw [hread_back at_]; simp
  have hslot'' : SlotSome mem s'' at_ row' := ⟨cnt, hcnt_t_back, hat_lt, hr''_at⟩
  have hcnt_eq : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows :=
    hcnt_t_back.trans hcnt.symm
  have hother_eq : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j := by
    intro j hj
    change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row')) j = _
    rw [hread_back j]; simp [hj, ht_row j]
  have hs''_turn : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok n →
      0 < n.val → s''.turn.val < n.val := by
    intro n hn hpos
    rw [hcnt_t_back] at hn; obtain rfl := ok_inj hn
    dsimp only [s'', turn']
    split
    · rename_i hlt_n; exact hlt_n
    · exact hpos
  have hcore : SentCorePreserved row row' :=
    sentCorePreserved_with_timer_resent_end hcore_after row.send_cold.timer_resent_end
  -- Extract active incarnation `inc` and wire decode.
  obtain ⟨cs, hR, hRows, hNB, hDue⟩ := rel'.witness
  set nm := slotRecordId at_ row
  have hwf_ft := (hRows.slot_wf at_ row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ready0.live
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, inc, hlast_inc, hrm0, _⟩ := hwf_ft
  obtain ⟨init, hcs_nm⟩ := List.getLast?_eq_some_iff.mp hlast_inc
  have hpair_eq : endsToPair row.ends = inc.pair := hrm0.pair_eq ready0.live
  obtain ⟨seg, hencs, _, hseq, hack, hdlen, hsyn, hfin, _⟩ :=
    emit_row_wire_spec now hd at_ row inc.pair out0 out' rel prep selected rel' hslot
      hpair_eq hout'_len hwr
  -- Instantiate `res.step` on `(s', s_emit, row, after)`.
  have hstep := res.step hR hRows hNB hDue hslot hslot_emit hcnt_emit hother_emit
    hs_emit_clk hs_emit_ro hs_emit_ao ready0 hfinOk0 hspan0 hrow_now0 hwr hsent hcore_after
    hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin ⟨_, rel'⟩ ⟨_, _, prep⟩ selected
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
      row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcPort, hdstPort, hrst_bit⟩ :=
    emit_ports_from_pair
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out0 out' seg inc.pair ready0 hspan0 hbuf hpair_eq hwr hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstep.no_rst_bit
  set t := s'.clock.val
  set more := rowSendMore row inc.pair
  let loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
  let tx : Tx :=
    { t := t
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := loc }
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair tx more (tcpIpRefusalOf f)
  set sfx : List (Ev Msg) := [.entry (.sent tx more)]
  set inc2 := Inc.appendOwn inc sfx
  set cs' := TcpLayerTopTimersTickReads.csAppend cs nm init inc sfx
  -- Transfer `RowMatchesInc`, `ChangedRows`, `ChangedNotBefore`, `ChangedDue` from `emit` to `unsent`.
  have hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ emitCallsEvs nm inc.pair t tx more emitAuxNil) nm after inc2 :=
    rowMatchesInc_after_emit hRows hslot hrm0 hcore_after hstep.touched_holds
  obtain ⟨hCR_e, hCNB_e, hCDue_e⟩ := hstep.post_slot hrm_emit
  have hrec_id_after : slotRecordId at_ after = nm := by
    simp only [nm, slotRecordId, hcore_after.generation_eq]
  have hft_after : HasFourTuple after.state := hcore_after.hasFourTuple_iff.mpr ready0.live
  have hgl_after : (cs' (slotRecordId at_ after)).getLast? = some inc2 := by
    rw [hrec_id_after]
    simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, TcpLayerTopTimersTickReads.extendMany, inc2]
    cases inc; rfl
  have hrm_emit' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2 := by
    simpa only [hrec_id_after] using hrm_emit
  have hrm_unsent' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      ((l ++ es) ++ [CallsEv.unsentSeg (slotRecordId at_ after) inc.pair tx more (tcpIpRefusalOf f)])
      (slotRecordId at_ after) row' inc2 :=
    rowMatchesInc_unsent_of_emit hrm_emit'
  have hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws) ((l ++ es) ++ [ev]) nm row' inc2 := by
    simpa only [hrec_id_after] using hrm_unsent'
  have hC_rows : ChangedRows mem laws config key s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCR_e' : ChangedRows mem laws config key s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCR_e
    have h := changedRows_unsent_of_emit hslot_emit hslot'' hft_after hgl_after
      hrm_emit' hrm_unsent' hCR_e'
    simpa only [hrec_id_after] using h
  have hC_nb : ChangedNotBefore mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCNB_e' : ChangedNotBefore mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCNB_e
    have h := changedNotBefore_unsent_of_emit (s'' := s'') (refusal := tcpIpRefusalOf f)
      (v := row.send_cold.timer_resent_end) hslot_emit hs_emit_clk.symm
      hft_after hgl_after hrm_emit' hCNB_e'
    simpa only [hrec_id_after] using h
  have hC_due : ChangedDue mem laws s'' cs' ((l ++ es) ++ [ev]) at_ row' inc2 := by
    have hCDue_e' : ChangedDue mem laws s_emit cs'
        ((l ++ es) ++ emitCallsEvs (slotRecordId at_ after) inc.pair t tx more emitAuxNil)
        at_ after inc2 := by
      simpa only [hrec_id_after] using hCDue_e
    have h := changedDue_unsent_of_emit (s'' := s'') (refusal := tcpIpRefusalOf f)
      (v := row.send_cold.timer_resent_end) hslot_emit hs_emit_clk.symm
      hft_after hgl_after hrm_emit' hCDue_e'
    simpa only [hrec_id_after] using h
  -- Prove `HostReads` on `toHostLog ((l ++ es) ++ [ev])`.
  have hci := rel'.clock_inv
  have hq := rel'.host_queue
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net0, hnet0, hown0, htr0⟩ := (hR.1 nm hrm0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
  have hnet_eq : net0 = rowNet row.ends.network := by
    rw [← hpair_eq] at hnet0
    cases hn : row.ends.network <;> simp [endsToPair, tcpToAddr, network, rowNet, hn] at hnet0 ⊢ <;>
      exact hnet0.symm
  subst net0
  have hent_time : ∀ y ∈ entries inc.log, y.time ≤ t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hci.host_time_le hrm0.in_names inc hinc_mem
  obtain ⟨htr_sent, _⟩ := endpointTraceUntimed_and_noPending_snoc_sent
    (tcpLocalConfigOf config.receive_bytes) key (rowNet row.ends.network) 0 tcpEndpointConfig
    inc.agreed (entries inc.log) inc.start.isReopened tx more htr0 hrm0.no_pending_obl hent_time
    (fun hr => by rw [hno_rst] at hr; cases hr) hrm0.not_ended hrm0.no_abort_call
    hstep.valid_sent hstep.sent_obl hstep.syn_ack_ts
  have hinc2_ok : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨rowNet row.ends.network, hnet0, fun ev0 hev0 => ?_, ?_⟩
    · have hown_eq : inc2.own = inc.own ++ sfx := by cases inc; rfl
      rw [hown_eq, List.mem_append] at hev0
      rcases hev0 with h1 | h2
      · exact hown0 ev0 h1
      · obtain rfl := List.mem_singleton.mp h2; trivial
    · rw [appendOwn_entries]
      exact htr_sent
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog ((l ++ es) ++ [ev])) cs' := by
    rw [toHostLog_append]
    change HostReads _ _ _ _ (toHostLog (l ++ es) ++ [.conn nm (emitSentTag inc.pair tx more)]) cs'
    have hext_eq :
        TcpLayerTopTimersTickReads.extendMany inc ([emitSentTag inc.pair tx more].map (·.ev)) =
          inc2 := by
      cases inc; rfl
    have htag_ok : TagOk inc.pair (emitSentTag inc.pair tx more) := by
      unfold TagOk Fits
      refine ⟨fun q hq => Option.some.inj hq.symm, fun _ => rfl, fun lp rp la h0 => ?_,
        by simp [emitSentTag, Ev.openCall, OpensOk]⟩
      simp only [emitSentTag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl, rfl⟩ := h0
      exact ⟨hsrcPort, hdstPort, rfl⟩
    have hhr := TcpLayerTopTimersTickReads.hostReads_append_entries hR hrm0.in_names hcs_nm
      [emitSentTag inc.pair tx more] hci.host_time_le
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact htag_ok)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
      (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; simp [EvOk, emitSentTag])
      (fun hend => by rw [hext_eq, hrm'.not_ended] at hend; cases hend)
      (by
        intro ys _ _ p hp
        have hlen_ys : TcpLayerTopRecoverable.total init + inc.own.length + ys.length =
            TcpLayerTopRecoverable.total init +
              (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).own.length := by
          rw [TcpLayerTopTimersTickReads.extendMany_own_length, List.length_map, Nat.add_assoc]
        rw [hlen_ys] at hp
        unfold stateOf at hp
        rw [TcpLayerTopRecoverable.current_last
          (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))) init] at hp
        dsimp only at hp
        have hpair_ext :
            (TcpLayerTopTimersTickReads.extendMany inc (ys.map (·.ev))).pair = inc.pair := by
          cases inc; rfl
        have hp_eq : p = inc.pair := by
          split at hp
          · simp at hp
          · split at hp
            · split at hp
              · split at hp <;> simp at hp
              · split at hp
                · rw [← hpair_ext]; simpa using hp
                · simp at hp
            · rw [← hpair_ext]; simpa using hp
        subst p
        unfold stateOf
        rw [TcpLayerTopRecoverable.current_last inc init]
        dsimp only
        have hlog_id : inc.carried ++ inc.own = inc.log := rfl
        have hpr_id : proj (entries (inc.carried ++ inc.own)) = inc.proto := rfl
        rw [hpr_id, hrm0.not_ended]
        by_cases hph : phase inc.agreed inc.proto = .start
        · have hst_ss : row.state = .SynSent := by
            have h1 : rowPhase row = .start := hrm0.phase_eq.symm.trans hph
            unfold rowPhase at h1
            have hft0 := ready0.live
            cases hst0 : row.state with
            | SynSent => rfl
            | Closed => simp [HasFourTuple, hst0] at hft0
            | Listen => simp [HasFourTuple, hst0] at hft0
            | _ => rw [hst0] at h1; simp at h1
          have hnl : listens inc.log = false := (hrm0.live_sync ready0.live).2 hst_ss
          have hlive_c := (hrm0.live_sync ready0.live).1
          have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
          have hany : (entries inc.log).any Entry.openCall = true := by
            unfold connectionLive at hlive_c
            simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive_c
            exact hlive_c.1
          have hao : activeOpen inc.log = true := by
            unfold activeOpen
            unfold listens at hnl
            generalize entries inc.log = tr at hany hnl ⊢
            unfold lastCall at hnl ⊢
            induction tr using List.reverseRecOn with
            | nil => simp at hany
            | append_singleton tr e ih =>
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.filterMap_cons] at hnl ⊢
              cases e with
              | user _ c =>
                cases c with
                | openActive _ _ _ => rfl
                | openPassive _ => simp at hnl
                | _ =>
                  simp only [List.any_append, List.any_cons, List.any_nil,
                    Entry.openCall, Bool.or_false] at hany
                  exact ih hany hnl
              | _ =>
                simp only [List.any_append, List.any_cons, List.any_nil,
                  Entry.openCall, Bool.or_false] at hany
                exact ih hany hnl
          rw [hlog_id]
          simp [hph, hnl, hao]
        · simp [hph])
      (by rw [hext_eq]; exact hinc2_ok)
      (by rw [hext_eq]; exact hstep.reopens_ok)
    simpa [emitSentTag] using hhr
  -- Build `SlotStep` for `(at_, row)` -> `(at_, row')`.
  have hStep : SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] t at_ row row' init inc inc2 :=
    { slot := hslot
      at_row := hr''_at
      count := hcnt_eq
      other := hother_eq
      generation_eq := hcore.generation_eq
      cs_nm := hcs_nm
      cs'_nm := by
        simp [cs', nm, TcpLayerTopTimersTickReads.csAppend,
          TcpLayerTopTimersTickReads.extendMany, inc2]
        cases inc; rfl
      cs'_other := fun n hn => by simp [cs', nm, TcpLayerTopTimersTickReads.csAppend, hn]
      start_eq := rfl
      pair_eq := rfl
      carried_eq := rfl
      agreed_eq := rfl
      match0 := hrm0
      quiet := fun h0 hh0 => by
        obtain rfl := List.mem_singleton.mp hh0
        exact ⟨emitSentTag inc.pair tx more, rfl, rfl, rfl⟩
      clk_le := le_refl _
      reports_owed := fun hr => hr }
  -- Prove `ClockInv` and `HostQueueInv`.
  have hev_time : ∀ e ∈ ([ev] : List (CallsEv Msg)), e.time = some t := fun e he => by
    obtain rfl := List.mem_singleton.mp he; rfl
  have hnd' : NonDecreasing ((l ++ es) ++ [ev]) :=
    TcpLayerTopTimersTickShared.nonDecreasing_append_list hci.non_decreasing
      (TcpLayerTopTimersReset.calls_time_le_clock hci) hev_time
  have hlat' : (tcpHostForm config.receive_bytes key).latest ((l ++ es) ++ [ev]) = t :=
    TcpLayerTopTimersTickShared.latest_append_const _ hci.clock_eq.symm hev_time
  have hClk'' : ClockInv mem laws config.receive_bytes key s'' ((l ++ es) ++ [ev]) :=
    { key_eq := hci.key_eq
      non_decreasing := hnd'
      clock_eq := hlat'.symm
      host_time_le := fun e he ta hta => by
        rw [toHostLog_append, List.mem_append] at he
        rcases he with he | he
        · exact hci.host_time_le e he ta hta
        · obtain rfl := List.mem_singleton.mp he
          simp only [HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta]
      owed_cap_pos := hci.owed_cap_pos
      owed_cap_ok := hci.owed_cap_ok
      owed_len_le := hci.owed_len_le
      owed_start_lt := hci.owed_start_lt
      turn_bound := hs''_turn
      deferred_clock := hci.deferred_clock
      row_now_le := fun j r0 hs0 => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.now_eq]; exact hci.row_now_le at_ row hslot
        · exact hci.row_now_le j r0 hs_old }
  have hPairs : ChangedPairs mem s'' at_ row' :=
    changedPairs_of_fourTuple hStep hRows hcore ready0.live
  have hRows'' : RowsInv mem laws config key s'' cs' ((l ++ es) ++ [ev]) :=
    rowsInv_after hStep hR hRows hR' hClk'' hC_rows hPairs
  have hNB'' : NotBeforeInv mem laws s'' cs' ((l ++ es) ++ [ev]) :=
    notBefore_after hStep hRows hNB hC_nb
  have hDue'' : DueInv mem laws s'' cs' ((l ++ es) ++ [ev]) :=
    due_after hStep hRows hDue hC_due
  obtain ⟨ost, host0, hq1, hq2, hq3, hq4, hq5⟩ := hq.owed_match
  have host' : owedState ((l ++ es) ++ [ev]) = some ost := by
    unfold owedState at host0 ⊢
    rw [owedFrom_append, host0]
    rfl
  obtain ⟨prs, hprs0, hprs_nd, hp2, hp3⟩ := hq.pending_reports_match
  have hprs' : pendingReports ((l ++ es) ++ [ev]) = some prs := by
    unfold pendingReports at hprs0 ⊢
    rw [pendingReportsFrom_append, hprs0]
    rfl
  have hlive' : row'.state ≠ .Closed := (hcore.ne_closed_listen ready0.live).1
  have hlive0 : row.state ≠ .Closed := by
    intro hc; have hf : HasFourTuple row.state := ready0.live; rw [hc] at hf; exact hf
  have hQ'' : HostQueueInv mem laws s'' ((l ++ es) ++ [ev]) :=
    { owed_match := by
        refine ⟨ost, host', hq1, hq2, hq3, ?_, ?_⟩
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
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact hq.deferred_rows_sync ⟨at_, row, hslot, hlive0, hbit⟩
        · exact hq.deferred_rows_sync ⟨j, r0, hs_old, hst0, hbit⟩
      deferred_row_logged := fun j r0 hs0 hst0 hbit => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [recordId_eq hStep]
          rw [show (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
              (row.cold_mask.val &&& conn.COLD_DEFERRED.val) from hcore.deferred_bit_eq] at hbit
          exact List.mem_append_left _ (hq.deferred_row_logged at_ row hslot hlive0 hbit)
        · exact List.mem_append_left _ (hq.deferred_row_logged j r0 hs_old hst0 hbit)
      deferred_owed_imp := hq.deferred_owed_imp
      deferred_mask_bits := hq.deferred_mask_bits
      deferred_at_far := hq.deferred_at_far
      reports_owed_sound := fun hro0 j r0 hs0 => by
        rcases slot_after hStep j r0 hs0 with ⟨hj, hr0⟩ | ⟨_, hs_old⟩
        · subst j; subst r0
          rw [hcore.reports_eq]; exact hq.reports_owed_sound hro0 at_ row hslot
        · exact hq.reports_owed_sound hro0 j r0 hs_old
      advice_owed_sound := fun hao0 j r0 hs0 => by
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
  -- Prove `Kept` across `[.down (.request hd.requested), .unsent f]`.
  have hKept'' : Kept (tcpHostForm config.receive_bytes key) tcpReading
      ((l ++ es) ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) := by
    have hhost2 : (tcpHostForm config.receive_bytes key).Allowed ((l ++ es) ++ [ev]) := by
      refine ⟨⟨cs', hR'⟩, ⟨ost, host'⟩, ⟨prs, hprs'⟩, hnd', ?_,
        TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩
      exact unmatchedIcmpOk_append rel'.kept.allowed.2.2.2.2.1
        (fun x hx _ _ => by obtain rfl := List.mem_singleton.mp hx; exact fun hc => nomatch hc)
    refine TcpLayerTopDataKept.kept_step rel'.kept hhost2 ?_ ?_ ?_ ?_
    · simp [tcpHostForm, HostCalls.form, CallsEv.below, tookBelow, tcpReading, ev]
    · simp [tcpHostForm, HostCalls.form, CallsEv.above, tookAbove, ev]
    · simp [ups, Machines.Calls.Ev.asUp, tcpHostForm, HostCalls.form, CallsEv.up, ev]
    · simp only [downs, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown,
        List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        tcpHostForm, HostCalls.form, CallsEv.down, ev]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
        ready0.cold_tx_sound ready0.tx_ok ready0.built_ok
      have hcast_le : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val ≤
          s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have hlen_le4 : hd.len.val ≤ 4294967295 := by
        have := ready0.len_eq; have := hbh.1; have := hbh.2.2.1; omega
      obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
        TcpLayerTopTimersReset.send_of_owed_fields
          ⟨row.ends, 0#u32, 0#u32, 0#u8, tos, row.settings.hop_limit, false, 0#u32, 0#u32⟩
          hd.len hlen_le4 hd.requested hsend
      simp only [tcpReading]
      refine ⟨?_, ?_, hrq_proto, ?_, ?_, ?_, rfl, ?_⟩
      · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · exact hrq_df
      · rw [hrq_tos, htos_div]; rfl
      · intro v hv
        have hv' : row.settings.hop_limit = some v := hrq_hop.symm.trans hv
        simp only [more, rowSendMore, hv']
      · rw [hrq_pay, ← hout'_len]; simp [tx, tcpOcts]
  have hnw'' : NoWireClose (toHostLog ((l ++ es) ++ [ev])) :=
    rel'.no_wire_close.appendCalls (NoWireClose.conn (fun _ hc => by cases hc))
  have hof'' : OpenFirstLog (toHostLog ((l ++ es) ++ [ev])) :=
    rel'.open_first.appendCalls (NoActiveOpen.conn (fun _ _ _ _ hc => by cases hc))
  have hRel'' : TcpTopRel mem laws config key s'' ((l ++ es) ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) :=
    ⟨hKept'', hClk'', hQ'', ⟨cs', hR', hRows'', hNB'', hDue''⟩, hnw'', hof''⟩
  have hclk_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now = t := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci, heff_eq]
  have hAt : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) [ev] := by
    rw [hclk_form]
    exact TcpLayerTopTimersTickShared.at_of_time_list _ hev_time
  have hproto_ext : inc2.proto = inc.proto ++ [.sent tx] :=
    (appendOwn_proto inc [.entry (.sent tx more)]).trans rfl
  have howned : ActiveRowOwns mem laws s'' ((l ++ es) ++ [ev]) nm inc2 :=
    ⟨at_, row', hslot'', hlive', recordId_eq hStep, hrm'⟩
  have hOnTime : OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
    rw [hclk_form]
    apply TcpLayerTopCloseHelpers.onTime_of_close_abort_step hci hR hRows hClk'' hQ'' hR' hRows''
      (le_refl t) (le_refl t) (active_before hStep hlive0) hStep.cs_nm hStep.cs'_nm
      hStep.cs'_other (fun n named => (names_after hStep n).mp named) hStep.agreed_eq ?_
      (Or.inl ⟨⟨[.sent tx], hproto_ext,
        (fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc),
        (fun e he => by obtain rfl := List.mem_singleton.mp he; rfl)⟩, howned⟩)
      (fun e he _ _ heq => by obtain rfl := List.mem_singleton.mp he; nomatch heq)
    intro j r0 cur hact
    rcases active_after hStep hRows j r0 cur hact with ⟨hj, hr0, hcur⟩ | ⟨hne_j, hprev⟩
    · subst j; subst r0; subst cur
      exact Or.inl ⟨rfl, rfl, ⟨[.sent tx], hproto_ext,
        fun e he rx => by obtain rfl := List.mem_singleton.mp he; intro hc; cases hc⟩,
        recordId_eq hStep⟩
    · exact Or.inr ⟨hne_j, other_id_ne j r0 hne_j, hprev⟩
  exact ⟨s'', [ev], hunsent, by simpa only [List.append_assoc] using hRel'', hAt, hOnTime⟩

end UnsentCondAndTimerRowUnsent

<<<<<<< HEAD
<<<<<<< HEAD
=======
/-! ## Section 4: End-to-End `MeetsRfc` Join Eliminating `hostLinkMtuZero` and `timerRowUnsentCond` -/

section AssemblyJoinOfEmitResidual

open TcpLayerTopPhases
open TcpLayerTopAssembly
open TcpLayerTopAssemblyDischarges
open TcpLayerTopAssemblyPhase4Join (IdleRestartPlusResidual timerIdleRestart_of_plus_residual)

/-- `PrepareStep` variant where `HostLinkMtuZero s'` is available to the `o = some hd`
continuation, matching `meetsRfc_pair_hostLinkMtuZero`. -/
def PrepareStepHz {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s l h} (now : U64),
    TcpTopRel mem laws config key s l h →
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    let Rel := TcpTopRel mem laws config key
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → HostLinkMtuZero s' →
        hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          Rel s'' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es)))

/-- Unified `PrepareStepHz` composer wiring `TickRecordSoundResidual`, `DeferredOriginResidual`,
`NoUnansweredOneSmssEce`, `IdleRestartPlusResidual`, `OfferRowResidual`, and `RowEmitResidual`
directly into `timer_row_unsent_of_emitResidual`, requiring neither `hostLinkMtuZero` nor
`timerRowUnsentCond`. -/
theorem prepareStepHz_of_plus_emitResidual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem laws config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key) :
    PrepareStepHz mem laws config key := by
  have dueOffer : TcpLayerTopTimersOfferRow.DueOfferReceipt mem laws config key :=
    TcpLayerTopTimersTickResidual.dueOffer_of_sound_tick_residuals mem
      plusRecords tickSound originResidual
      (TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus plusRecords noUnansweredEce)
  have idleRestart : TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key :=
    timerIdleRestart_of_plus_residual plusRecords idleResidual
  have rowEmitInputs : TcpLayerTopTimersRowEmit.RowEmitInputs mem laws config key :=
    TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual
      timerRowEmitResidual
  intro s l h now rel
  by_cases hcase : s.owed_len.val > 0 ∧
      ((s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨
        s.deferred_at ≠ effNow s now)
  · obtain ⟨o, s', es, run, _, kept, timed, rest, hnone⟩ :=
      TcpLayerTopTimersProgressWrap.prepare_owed_reset_step mem now rel hcase.1 hcase.2
    exact ⟨o, s', es, run, kept, timed, fun hd eq _ => rest hd eq, hnone⟩
  · have hrem : s.owed_len = 0#usize ∨
        ((s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧
          s.deferred_at = effNow s now) := by
      by_cases hemp : s.owed_len = 0#usize
      · exact Or.inl hemp
      · right
        have hpos : s.owed_len.val > 0 :=
          Nat.pos_of_ne_zero (fun z => hemp (UScalar.eq_of_val_eq z))
        by_cases hbit : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
        · exact absurd ⟨hpos, Or.inl hbit⟩ hcase
        · refine ⟨hbit, ?_⟩
          by_contra hne
          exact hcase ⟨hpos, Or.inr hne⟩
    obtain ⟨_, _, rows, _, _⟩ := rel.witness
    obtain ⟨count, counted, _⟩ := rows.count_ok
    obtain ⟨o, s', es, run, kept, timed, onTime⟩ :=
      TcpLayerTopTimersProgressWrap.prepare_records_of_offers_at_prior mem now rel count counted
        (fun asked current prior i hAsked currRel priorAt _ => by
          obtain ⟨present, back, actual, write⟩ := laws.rows.1 current.rows i
          cases present with
          | none =>
            have offerNone : Tcp.offer mem current i asked = ok (none, current) := by
              unfold Tcp.offer
              rw [write, bind_ok]
              have hback := laws.rows.2.2.2 current.rows i back write
              simp [hback]
            refine ⟨none, current, [], offerNone,
              by simpa only [List.append_nil] using currRel, ?_, ?_⟩
            · intro _ hmem; cases hmem
            · intro hrec; simpa only [List.append_nil] using hrec
          | some row =>
            exact TcpLayerTopTimersOfferRow.offer_row_records_at_prior mem now asked rel hAsked
              currRel priorAt actual dueOffer idleRestart (fun {_ _ _} now0 {_ _} rel0 slot0 =>
                TcpLayerTopTimersOfferRowInputs.offerRowInputs_of_residual mem now0 rel0 slot0
                  (timerOfferRowResidual now0 rel0 slot0)))
    refine ⟨o, s', es, run, kept, timed, ?_, ?_⟩
    · intro hd eq hz'
      subst o
      obtain ⟨_, hreset | ⟨at_, _, hrow, _, _⟩⟩ :=
        TcpLayerTopTimersBurstHost.prepare_some_spec now hd rel run
      · obtain ⟨hbound, hemit, hunsent, hdef⟩ :=
          TcpLayerTopTimersColdReset.timerResetColdFallback_live now hd rel hrem run hreset kept
        exact ⟨hbound, trivial, onTime, hemit, hunsent, hdef⟩
      · exact ⟨TcpLayerTopTimersBurstHost.prepare_row_payload_bound rel run hrow, trivial, onTime,
          TcpLayerTopTimersRowEmit.timer_row_emit rowEmitInputs now hd at_ rel run hrow kept,
          fun f => timer_row_unsent_of_emitResidual timerRowEmitResidual now hd at_ rel run hrow
            kept hz' f,
          TcpLayerTopTimersRowDeferred.timerRowDeferred_live now hd at_ rel run hrow kept⟩
    · intro eq
      subst o
      exact TcpLayerTopTimersFinished.prepare_none_continuations mem now rel run kept onTime

/-- Thread `WithHostLinkMtuZero (TcpTopInvPlus mem laws config key)` through `MeetsRfc` from
`PrepareStepHz` via `meetsRfc_pair_hostLinkMtuZero`. -/
theorem tcp_meets_rfc_plus_of_data_close_plus_hz {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openActive : OpenActive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openPassive : OpenPassive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataArrivePlus : TcpLayerTopDataArriveQuietInputs.DataArrivePlus mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (closeInputsPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key
        s l h now b)
    (prepareHz : PrepareStepHz mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let p1 := phase_one_handshake icmpArrive handshakeTransport openActive openPassive
  obtain ⟨hInitPair, hMeets⟩ :=
    meetsRfc_pair_hostLinkMtuZero mem config arenas key s₀ start
      (TcpTopInvPlus mem laws config key)
      (TcpLayerTopRowsInvPlus.tcp_new_inv_plus hBuf hRuns hRows hOwed config arenas key s₀ start)
      (fun hRel _ => hRel.toRel.kept)
      (fun {s l h} now b hRel _ => by
        cases b with
        | ProbeDue p pn =>
          obtain ⟨a, s', ha, hh, ⟨es, hr, hat, hon, hhe, hrf⟩ | h2⟩ :=
            TcpLayerTopRowsInvPlusArrive.arrive_probe_due_plus now p pn hRel
          · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
          · exact ⟨a, s', ha, hh, Or.inr h2⟩
        | Upward u =>
          have hnotProbe : ∀ p pn,
              (fictionet_interface_datagrams.Up.Upward u : Bl) ≠ .ProbeDue p pn :=
            fun _ _ h0 => by cases h0
          have hObl : ArriveObl mem laws config key s l h now (.Upward u) := by
            by_cases h2 : IsPhase2Arrival mem s (.Upward u)
            · exact dataArrivePlus now (.Upward u) hRel h2
            · by_cases h3 : IsPhase3Arrival mem s (.Upward u)
              · exact TcpLayerTopCloseArrivalRoute.arrive_phase_three now (.Upward u) hRel.toRel h3
                  (closeInputsPlus now (.Upward u) hRel h3)
              · exact p1.arrive_handshake now (.Upward u) hRel.toRel ⟨h2, h3⟩
          obtain ⟨a, s', ha, hh, hdisj⟩ := hObl
          rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
          · let hRel' := records.arrive hnotProbe hRel ha hr
            refine ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hRel', hat, hon, ?_, ?_⟩⟩
            · intro hheld
              obtain ⟨hdrop, hheldPart⟩ := hhe hheld
              obtain ⟨s1, es1, hrel1, hr1, hat1, hon1⟩ := hdrop
              refine ⟨⟨s1, es1, hrel1, records.release hRel' hrel1 hr1, hat1, hon1⟩, ?_⟩
              obtain ⟨o, hheldEq, hheldCases⟩ := hheldPart
              refine ⟨o, hheldEq, fun x hx => ?_⟩
              obtain ⟨⟨s2, es2, hrel2, hr2, hat2, hon2⟩, hback⟩ := hheldCases x hx
              refine ⟨⟨s2, es2, hrel2, records.release hRel' hrel2 hr2, hat2, hon2⟩, ?_⟩
              intro why hwhy
              obtain ⟨k, hkr, s3, es3, hrel3, hr3, hat3, hon3⟩ := hback why hwhy
              exact ⟨k, hkr, s3, es3, hrel3, records.release hRel' hrel3 hr3, hat3, hon3⟩
            · intro x hup why hwhy
              obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hup why hwhy
              exact ⟨s'', es', href, records.refused hRel' href hr'', hat', hon'⟩
          · rcases h2 with ⟨ha', howes, hctrl, es, hr, hat, hon⟩
            exact ⟨a, s', ha, hh, Or.inr ⟨ha', howes, hctrl, es,
              records.arrive hnotProbe hRel ha hr, hat, hon⟩⟩)
      (fun now q hRel _ => by
        rcases q with ⟨c, data, out⟩
        cases c with
        | OpenActive row la lp ra rp =>
          exact records.call_open_active now row la lp ra rp data out hRel
        | OpenPassive row lp bound =>
          exact records.call_open_passive now row lp bound data out hRel
        | Send nm urgent =>
          exact TcpLayerTopDataSend.call_send_plus now nm urgent data out hRel
        | Receive nm =>
          exact TcpLayerTopDataRecv.call_receive_plus now nm data out hRel
        | Close nm =>
          exact TcpLayerTopCloseCall.call_close_plus now nm data out hRel
        | Abort nm =>
          exact TcpLayerTopCloseAbort.call_abort_plus now nm data out hRel
        | Status nm =>
          exact records.call_status now nm data out hRel
        | Set nm setting =>
          exact records.call_set now nm setting data out hRel)
      (fun now hRel _ => by
        obtain ⟨p, s', es, hpull, hr, hat, hon, hrf⟩ :=
          TcpLayerTopClosePullStep.pull_step now hRel.toRel
        let hRel' := records.pull hRel hpull hr
        refine ⟨p, s', es, hpull, hRel', hat, hon, ?_⟩
        intro x hp why hwhy
        obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hp why hwhy
        exact ⟨s'', es', href, records.refused hRel' href hr'', hat', hon'⟩)
      (fun now hRel _ => by
        obtain ⟨o, s', es, hprep, hr, hat, hsome, hnone⟩ := prepareHz now hRel.toRel
        let hRel' := records.prepare hRel hprep hr
        refine ⟨o, s', es, hprep, hRel', hat, ?_, hnone⟩
        intro hd ho hz'
        obtain ⟨hlen, htrue, hon, hemit, hunsent, hdef⟩ := hsome hd ho hz'
        refine ⟨hlen, htrue, hon, ?_, ?_, ?_⟩
        · intro out hout
          obtain ⟨s'', out', es', he, hlen', hr'', hat', hon'⟩ := hemit out hout
          exact ⟨s'', out', es', he, hlen', records.emit hRel' he hr'', hat', hon'⟩
        · intro f
          obtain ⟨s'', es', hu, hr'', hat', hon'⟩ := hunsent f
          exact ⟨s'', es', hu, records.unsent hRel' hu hr'', hat', hon'⟩
        · obtain ⟨s'', es', hd', hr'', hat', hon'⟩ := hdef
          exact ⟨s'', es', hd', records.deferred hRel' hd' hr'', hat', hon'⟩)
      (fun hRel _ => by
        obtain ⟨s', hu, hr⟩ := TcpLayerTopTimersDeferred.unblocked_step hRel.toRel
        exact ⟨s', hu, records.unblocked hRel hu hr⟩)
      (fun hRel _ => TcpLayerTopTimersWakeStep.wake_step hRel.toRel)
      (by
        obtain ⟨rank, burst, h1, h2, h3, h4, h5, h6⟩ :=
          TcpLayerTopTimersProgressWrap.progress_step_of_prepare_step mem laws config key
            (fun now rel => by
              obtain ⟨o, s', es, run, kept, _⟩ := prepareHz now rel
              exact ⟨o, s', es, run, kept⟩)
        exact ⟨rank, burst,
          fun now s' hRel => h1 now s' hRel.toRel,
          fun now s' hRel => h2 now s' hRel.toRel,
          fun now s' hRel => h3 now s' hRel.toRel,
          fun now s' s'' w hRel => h4 now s' s'' w hRel.toRel,
          fun now hd s' out s'' out' hRel => h5 now hd s' out s'' out' hRel.toRel,
          fun now hd s' f s'' hRel => h6 now hd s' f s'' hRel.toRel⟩)
  exact ⟨WithHostLinkMtuZero (TcpTopInvPlus mem laws config key), hInitPair, hMeets⟩

/-- Drop-in replacement for `TcpLayerTopAssemblyPhase4Join.tcp_meets_rfc_plus_joined_dataPlus`
that threads `HostLinkMtuZero` via `meetsRfc_pair_hostLinkMtuZero` and discharges
`Layer.unsent` on `Prepared.Row` directly from `RowEmitResidual` via
`timer_row_unsent_of_emitResidual`, eliminating both `hostLinkMtuZero` and
`timerRowUnsentCond`. -/
theorem tcp_meets_rfc_plus_joined_of_emitResidual {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      RowReads row inc)
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (dataQuietResidual : TcpLayerTopDataArriveQuietInputs.DataQuietGoResidual)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (effNow s now) →
        s.owed_len = Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row
        (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let plusRec := fun {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_ : RowsInv mem laws config key s cs l) => (plusRecords rel reads).2
  have hprepHz : PrepareStepHz mem laws config key :=
    prepareStepHz_of_plus_emitResidual plusRec
      (fun now rel slot => (tickSound now rel slot).toTickRecordCoreResidual)
      originResidual noUnansweredEce
      idleResidual timerOfferRowResidual timerRowEmitResidual
  have hprepTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now rel
    obtain ⟨o, s', _, run, _⟩ := hprepHz now rel
    exact ⟨o, s', run⟩
  have htickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row (effNow s now) := by
    intro s l h cs now i row rel reads slot
    exact TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus now rel reads
      (plusRecords rel reads) slot (tickSound now rel slot)
  have htickDeferred : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key :=
    TcpLayerTopTimersTickResidual.tickDeferredReceipt_of_plus_residual mem plusRec originResidual
      (TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus plusRec noUnansweredEce)
  exact tcp_meets_rfc_plus_of_data_close_plus_hz mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    icmpArrive
    handshakeTransport
    (fun now row la lp ra rp data out rel =>
      TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel)
    (fun now row lp bound data out rel =>
      TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel)
    (TcpLayerTopDataArriveQuietInputs.dataArrive_plus_of_due_and_residual dataDuePlus
      dataQuietResidual)
    (closeInputs_plus_of_rowReads_live hprepTotal rowReads closeGoInputs peerFinGoInputs
      htickInputs htickDeferred closingDueDeferredControl peerFinDeferredControl)
    hprepHz
    records

/-- Companion replacement for `TcpLayerTopAssemblyPhase4Join.tcp_meets_rfc_plus_joined`
(`DataQuietGoInputsResidual` Phase-2 route) eliminating both `hostLinkMtuZero` and
`timerRowUnsentCond`. -/
theorem tcp_meets_rfc_plus_joined_rel_of_emitResidual {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      RowReads row inc)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataQuietGoInputsResidual : TcpLayerTopDataArriveQuietInputs.DataQuietGoInputsResidual)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv} (now : U64) (b : Bl),
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (effNow s now) →
        s.owed_len = Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row
        (effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let plusRec := fun {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_ : RowsInv mem laws config key s cs l) => (plusRecords rel reads).2
  have hprepHz : PrepareStepHz mem laws config key :=
    prepareStepHz_of_plus_emitResidual plusRec
      (fun now rel slot => (tickSound now rel slot).toTickRecordCoreResidual)
      originResidual noUnansweredEce
      idleResidual timerOfferRowResidual timerRowEmitResidual
  have hprepTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now rel
    obtain ⟨o, s', _, run, _⟩ := hprepHz now rel
    exact ⟨o, s', run⟩
  have htickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row (effNow s now) := by
    intro s l h cs now i row rel reads slot
    exact TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus now rel reads
      (plusRecords rel reads) slot (tickSound now rel slot)
  have htickDeferred : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key :=
    TcpLayerTopTimersTickResidual.tickDeferredReceipt_of_plus_residual mem plusRec originResidual
      (TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus plusRec noUnansweredEce)
  exact tcp_meets_rfc_plus_of_data_close_plus_hz mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    icmpArrive
    handshakeTransport
    (fun now row la lp ra rp data out rel =>
      TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel)
    (fun now row lp bound data out rel =>
      TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel)
    (fun now b hRel h2 =>
      dataArrive_of_rowReads_live hprepTotal htickInputs htickDeferred dataDeferredControl
        rowReads (TcpLayerTopDataArriveQuietInputs.dataQuietGoInputs_of_inputsResidual
          dataQuietGoInputsResidual) now b hRel.toRel h2)
    (closeInputs_plus_of_rowReads_live hprepTotal rowReads closeGoInputs peerFinGoInputs
      htickInputs htickDeferred closingDueDeferredControl peerFinDeferredControl)
    hprepHz
    records

end AssemblyJoinOfEmitResidual
>>>>>>> rebuild/agy-tcp-tick-record-fields
=======
>>>>>>> rebuild/claude-tcp-16-close-go

#print axioms hostLinkMtuZero_owe_with_ts
#print axioms hostLinkMtuZero_settle_listen
#print axioms hostLinkMtuZero_clear_deferred
#print axioms hostLinkMtuZero_unblocked
#print axioms hostLinkMtuZero_wrap
#print axioms hostLinkMtuZero_want
#print axioms hostLinkMtuZero_release
#print axioms hostLinkMtuZero_takes_refused
#print axioms hostLinkMtuZero_pull_report
#print axioms hostLinkMtuZero_pull_report_at
#print axioms hostLinkMtuZero_pull
#print axioms hostLinkMtuZero_flush_row_reset
#print axioms hostLinkMtuZero_host_open_active
#print axioms hostLinkMtuZero_host_open_passive
#print axioms hostLinkMtuZero_host_send
#print axioms hostLinkMtuZero_host_receive
#print axioms hostLinkMtuZero_host_close
#print axioms hostLinkMtuZero_host_abort
#print axioms hostLinkMtuZero_host_set
#print axioms hostLinkMtuZero_host_call
#print axioms hostLinkMtuZero_api_call
#print axioms hostLinkMtuZero_report
#print axioms hostLinkMtuZero_tick_row_for_take
#print axioms hostLinkMtuZero_take_general
#print axioms hostLinkMtuZero_take
#print axioms hostLinkMtuZero_take_with_ce
#print axioms hostLinkMtuZero_arrive
#print axioms hostLinkMtuZero_not_implied_by_tcpTopInvPlus
#print axioms meetsRfc_pair_hostLinkMtuZero
#print axioms sentCorePreserved_with_timer_resent_end
#print axioms part_same_with_timer_resent_end
#print axioms toHostLog_unsentSeg_eq_emitCallsEvs
#print axioms ackDeferredBelow_snoc_unsentSeg_iff
#print axioms ackDeferredBelow_snoc_emitCallsEvs_iff
#print axioms rowMatchesInc_of_toHostLog_eq
#print axioms rowMatchesInc_unsent_of_emit
#print axioms changedRows_unsent_of_emit
#print axioms changedNotBefore_unsent_of_emit
#print axioms changedDue_unsent_of_emit
#print axioms rowRecords_with_timer_resent_end
#print axioms recordsInv_after_unsent
#print axioms recordsInv_unsent_non_row
#print axioms send_of_with_tos_hop
#print axioms sendOk_and_validExtra_of_validTraceUntimed
#print axioms ackDeadlinesLive_of_recoverable
#print axioms unsentSentCond_of_emitResidual_and_recoverable
#print axioms timer_row_unsent_of_emitResidual

end TcpLayerTopTimersRowUnsentCond
