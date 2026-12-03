import TcpLayerTopRowRecoveryFrame
import TcpLayerStepClock
import TcpLayerTopTimersRowUnsentTimerRowUnsent
import TcpLayerTopTimersRowEmitInputs
import TcpLayerTopRowReadsFrame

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

2. **Refusal row and call-log frames**:
   * Refusal restores the timer resend frontier and sets NEXT to MAX in
     timeout recovery. The sent event removes the owed SYN,ACK from the
     carried reply list, and the refusal keeps the send cursor bounds.
   * The proof transfers row, deadline, and record invariants to the
     refused writeback. Its call log has the sent entry, with an unsent
     segment event at the layer boundary.

3. **Inputs for the selected unsent step**:
   * Extracts `SendOk` and `UnsentSentCond.valid_extra` from the valid sent
     trace, and reads the ACK deadlines from `Recoverable`.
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
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refusedRow refusalPhase unsentAfterSent_persist unsentAfterSent_finite_persist
  unsentAfterSent_persistWake unsentAfterSent_timersWake)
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

theorem hostLinkMtuZero_owe_with_ts {M Bf Rn Rw Ow Ls : Type} (mem : memory.Memory M Bf Rn Rw Ow Ls)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {ends : conn.Ends} {reply : arrive.Reply}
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

theorem hostLinkMtuZero_settle_listen {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    {s s' : Tcp M Bf Rn Rw Ow Ls} {at_ : Usize} {b : Bool}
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

theorem hostLinkMtuZero_clear_deferred {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_unblocked {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
    (hz : HostLinkMtuZero s)
    (h : (tcpTakes mem).LayerInst.unblocked s = ok s') :
    HostLinkMtuZero s' := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s' at h
  unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at h
  split at h
  · exact hostLinkMtuZero_clear_deferred mem hz h
  · obtain rfl := ok_inj h; exact hz

theorem hostLinkMtuZero_wrap {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
    {now : U64} {rq : fictionet_core.layer.NoUnit} {out out' : Slice U8}
    (_hz : HostLinkMtuZero s)
    (_h : (tcpTakes mem).LayerInst.wrap s now rq out = ok (s', out')) :
    HostLinkMtuZero s' := by
  cases rq

theorem hostLinkMtuZero_want {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
    {now : U64} {rq : fictionet_core.layer.NoUnit}
    (_hz : HostLinkMtuZero s)
    (_h : (tcpTakes mem).LayerInst.want s now rq = ok s') :
    HostLinkMtuZero s' := by
  cases rq

theorem hostLinkMtuZero_release {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
    {now : U64} {refused : Option Unit}
    (hz : HostLinkMtuZero s)
    (h : (tcpTakes mem).HoldsInst.release s now refused = ok s') :
    HostLinkMtuZero s' := by
  change Tcp.Insts.Fictionet_coreLayerHoldsTuple.release mem s now refused = ok s' at h
  unfold Tcp.Insts.Fictionet_coreLayerHoldsTuple.release at h
  obtain rfl := ok_inj h
  exact hz

theorem hostLinkMtuZero_takes_refused {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_pull_report {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_pull_report_at {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
    {now : U64} {p : fictionet_core.layer.Pulled Ab}
    (hz : HostLinkMtuZero s)
    (h : Tcp.pull_report_at mem s now = ok (p, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.pull_report_at at h
  obtain ⟨⟨_, s1⟩, hclk, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  exact hostLinkMtuZero_pull_report mem (hostLinkMtuZero_step_clock mem hz hclk) h

theorem hostLinkMtuZero_pull {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_flush_row_reset {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls} {at_ : Usize}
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

theorem hostLinkMtuZero_host_open_active {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_host_open_passive {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_host_send {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_host_receive {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_host_close {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_host_abort {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_host_set {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_host_call {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_api_call {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_report {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

theorem hostLinkMtuZero_tick_row_for_take {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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

private theorem hostLinkMtuZero_take_row_tail {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    {self2 s' : Tcp M Bf Rn Rw Ow Ls} {at_ : Usize}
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

theorem hostLinkMtuZero_take_general {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok_fast h
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              apply ite_ok_fast h
              · intro h
                obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
                subst hs
                exact hz2
              · intro h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                apply ite_ok_fast h
                · intro h
                  obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
                  subst hs
                  exact hz2
                · intro h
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
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok_fast h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok_fast h
            · intro h
              obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
              subst hs
              exact hz2
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              apply ite_ok_fast h
              · intro h
                obtain ⟨_, hs⟩ := Prod.mk.inj (ok_inj h)
                subst hs
                exact hz2
              · intro h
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

private theorem hz_of_prod_ok {M Bf Rn Rw Ow Ls α : Type}
    {a b : α} {r s' : Tcp M Bf Rn Rw Ow Ls}
    (h : ok (a, r) = ok (b, s')) (hr : HostLinkMtuZero r) : HostLinkMtuZero s' := by
  rw [← (Prod.mk.inj (ok_inj h)).2]
  exact hr

theorem hostLinkMtuZero_take {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {now : U64} {arr : Arrived}
    (hz : HostLinkMtuZero s)
    (h : Tcp.take mem s network bytes syns now = ok (arr, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.take at h
  obtain ⟨⟨_, self1⟩, hclk, h⟩ := bind_ok_inv h
  have hz1 := hostLinkMtuZero_step_clock mem hz hclk
  have hzr : ∀ (t : Rw), HostLinkMtuZero ({ self1 with rows := t } : Tcp M Bf Rn Rw Ow Ls) :=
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

theorem hostLinkMtuZero_take_with_ce {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {arr : Arrived}
    (hz : HostLinkMtuZero s)
    (h : Tcp.take_with_ce mem s network bytes syns ce now = ok (arr, s')) :
    HostLinkMtuZero s' := by
  unfold Tcp.take_with_ce at h
  split at h
  · exact hostLinkMtuZero_take_general mem hz h
  · exact hostLinkMtuZero_take mem hz h

theorem hostLinkMtuZero_arrive {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) {s s' : Tcp M Bf Rn Rw Ow Ls}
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
theorem hostLinkMtuZero_not_implied_by_tcpTopInvPlus {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow Ls} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hInv : TcpTopInvPlus mem laws config key s l h) :
    let s1500 : Tcp M Bf Rn Rw Ow Ls := { s with link_mtu := (1500#u32, 1500#u32) }
    TcpTopInvPlus mem laws config key s1500 l h ∧
    TcpTopRel mem laws config key s1500 l h ∧
    ¬ HostLinkMtuZero s1500 := by
  rcases hInv with ⟨hKept, hClk, hQ, ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩, hNW, hNRC, hOF⟩
  let hInv1500 : TcpTopInvPlus mem laws config key
      { s with link_mtu := (1500#u32, 1500#u32) } l h :=
    { kept := hKept
      clock_inv := { hClk with }
      host_queue := { hQ with }
      witness := ⟨cs, hR, ⟨{ hRows with }, hRec⟩, { hNB with }, { hDue with }⟩
      no_wire_close := hNW
      no_rtt_cleared := hNRC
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
def WithHostLinkMtuZero {M Bf Rn Rw Ow Ls : Type}
    (Rel : Tcp M Bf Rn Rw Ow Ls → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow Ls) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  Rel s l h ∧ HostLinkMtuZero s

/-- Zero-edit `MeetsRfc` combinator threading `HostLinkMtuZero` from `Tcp.new` across
every `MeetsRfc` transition so `prepare` (and in particular `timerRowUnsent`) receives
both `hz : HostLinkMtuZero s` and `hz' : HostLinkMtuZero s'` without altering `TcpLayerTopInv`. -/
theorem meetsRfc_pair_hostLinkMtuZero {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow Ls)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow Ls)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (Rel : Tcp M Bf Rn Rw Ow Ls → List (CallsEv Msg) → List LayerEv → Prop)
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
      ∃ (rank burst : Tcp M Bf Rn Rw Ow Ls → Nat),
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

/-! ## Unsent segment frame equivalences -/

section UnsentEmitEquiv

/-- The refusal's cursor and persist updates keep the structural frame. -/
theorem sentCorePreserved_unsentAfterSent {B E : Type} {occ : Bool} {row after : conn.Conn B E}
    (hcore : SentCorePreserved row after) :
    SentCorePreserved row (unsentAfterSent occ after) :=
  hcore.trans { SentCorePreserved.refl after with }

private theorem part_same_unsentAfterSent {B E : Type} {occ : Bool} (after : conn.Conn B E)
    (p : Part) (next : p ≠ .sendNext) : p.Same after (unsentAfterSent occ after) := by
  cases p <;> dsimp only [Part.Same] <;>
    repeat (first | exact rfl | exact le_refl _ | exact (next rfl).elim | apply And.intro)

private theorem unsentAfterSent_next_bounds {B E : Type} {occ : Bool} (after : conn.Conn B E)
    (bound : after.send.next.val ≤ after.send.max.val) :
    after.send.next.val ≤ (unsentAfterSent occ after).send.next.val ∧
      (unsentAfterSent occ after).send.next.val ≤ after.send.max.val := by
  change after.incarnation.send.next.val ≤ (unsentAfterSent occ after).incarnation.send.next.val ∧
    (unsentAfterSent occ after).incarnation.send.next.val ≤ after.incarnation.send.max.val
  cases recovery : refusalPhase occ after <;>
    simp only [unsentAfterSent, recovery]
  case None => exact ⟨Nat.le_refl _, bound⟩
  case Fast => exact ⟨Nat.le_refl _, bound⟩
  case Timeout => exact ⟨bound, Nat.le_refl _⟩

/-- A non-reset send discharges an owed SYN,ACK at the unique queue head. -/
theorem synAck_not_owed_after_non_rst {a : Agreed} {p : List Event} {tx : Tx}
    (old : TcpLayerTopRowSynUnacked.SynAckHeadLog a p)
    (noRst : tx.seg.header.flags.rst = false) :
    Reply.synAck ∉ owedReplies a (p ++ [.sent tx]) := by
  intro member
  rw [TcpProtoSpec.ResetProgress.owedReplies_append] at member
  unfold TcpProtoSpec.owedStep at member
  simp only [noRst, Bool.false_eq_true, ↓reduceIte] at member
  revert member
  generalize queue : owedReplies a p = replies
  cases replies with
  | nil => intro empty; cases empty
  | cons r rest =>
    intro member
    have inTail := List.mem_of_mem_filter member
    have inQueue : Reply.synAck ∈ owedReplies a p := by
      rw [queue]
      exact List.mem_cons_of_mem _ inTail
    have noDuplicate := (old inQueue).2.2
    rw [queue] at noDuplicate
    exact noDuplicate inTail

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
theorem rowMatchesInc_unsent_of_emit {Bf Rn : Type} {occ : Bool}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hm : RowMatchesInc lwB lwE (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) nm after inc2)
    (bounds : after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (noSynAck : after.state ≠ .TimeWait → Reply.synAck ∉ owedReplies inc2.agreed inc2.proto) :
    RowMatchesInc lwB lwE (l' ++ [CallsEv.unsentSeg nm pair tx more refusal]) nm
      (unsentAfterSent occ after) inc2 := by
  have hlog : toHostLog (l' ++ [CallsEv.unsentSeg nm pair tx more refusal]) =
      toHostLog (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) := by
    rw [toHostLog_append, toHostLog_append, toHostLog_unsentSeg_eq_emitCallsEvs]
  have hm1 := rowMatchesInc_of_toHostLog_eq hlog hm
  refine rowMatchesInc_row_step hm1 [.sendNext]
    (fun p away => part_same_unsentAfterSent after p (fun next => away (next ▸ List.mem_singleton_self _)))
    ?_
  intro f hit
  have readsNext : f = Fld.owed_sync := by
    cases f <;> first | rfl | cases hit
  subst f
  intro four r member
  rcases hm.owed_sync four r member with ack | data | ⟨rfl, nextIss⟩
  · exact Or.inl ack
  · exact Or.inr (Or.inl data)
  · by_cases timeWait : after.state = .TimeWait
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      have unaMax := congrArg UScalar.val (hm.tw_una_max timeWait)
      obtain ⟨lower, upper⟩ := bounds
      have nextMax : after.send.next = after.send.max := by
        apply UScalar.eq_of_val_eq
        omega
      change (unsentAfterSent occ after).incarnation.send.next = after.incarnation.send.iss
      cases recovery : refusalPhase occ after <;>
        simp only [unsentAfterSent, recovery] <;> first | exact nextIss | exact nextMax.symm.trans nextIss
    · exact (noSynAck timeWait member).elim

/-- Transfer `ChangedRows` from `Layer.emit`'s post-state `(s_emit, after, evs_emit)` to
`Layer.unsent`'s post-state `(s'', row', [ev_unsent])`. -/
theorem changedRows_unsent_of_emit {M Bf Rn Rw Ow Ls : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow Ls} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hslot'' : SlotSome mem s'' at_
      (unsentAfterSent occ after))
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hrm_unsent : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      (slotRecordId at_ after)
      (unsentAfterSent occ after) inc2)
    (hCR : ChangedRows mem laws config key s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedRows mem laws config key s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  let row' : conn.Conn Bf Rn :=
    (unsentAfterSent occ after)
  have hft' : HasFourTuple row'.state := hft
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hne_cl' : row'.state ≠ .Closed := hne_cl
  have hne_li' : row'.state ≠ .Listen := fun hl => by rw [hl] at hft'; exact hft'
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  have w16 := hCR.slot_wf.connected
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _, _, _, hgen_pos⟩ := w16 hft
  have nextBounds := unsentAfterSent_next_bounds (occ := occ) after f4
  refine
    { cold_mask_sound := hCR.cold_mask_sound
      live_no_reset := hCR.live_no_reset
      live_no_close_report := hCR.live_no_close_report
      est_fin_none := hCR.est_fin_none
      est_recv_fin := hCR.est_recv_fin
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
      slot_wf := { hCR.slot_wf with
          closed := fun hc => absurd hc hne_cl'
          listener := fun hl => absurd hl hne_li'
          connected := fun _ => ⟨f1, f2, f3.trans nextBounds.1, nextBounds.2, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
              f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              inc2, hgl, hrm_unsent, hgen_pos⟩ }
      closed_inc_ended := fun hno =>
        False.elim (hno ⟨at_, row', hslot'', hne_cl', rfl, hrm_unsent⟩)
      reopen_saved_sync := fun _ => hCR.reopen_saved_sync hact_emit }

/-- Transfer `ChangedNotBefore` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedNotBefore_unsent_of_emit {M Bf Rn Rw Ow Ls : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {s_emit s'' : Tcp M Bf Rn Rw Ow Ls} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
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
      (unsentAfterSent occ after)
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
      persist_floor := fun _ armed => by
        have kept := unsentAfterSent_finite_persist (sent := after) armed
        rw [kept] at armed ⊢
        exact hCNB.persist_floor hact_emit armed
      persist_at_una := fun _ => by
        rw [hclk_eq]
        exact unsentAfterSent_persistWake (hCNB.persist_at_una hact_emit)
      time_wait_exact := fun _ => hCNB.time_wait_exact hact_emit
      time_wait_only := hCNB.time_wait_only
      user_timeout_valid := hCNB.user_timeout_valid
      idle_positive_and_eligible := hCNB.idle_positive_and_eligible
      idle_deadlines_exact := hCNB.idle_deadlines_exact
      rtt_min_floor := hCNB.rtt_min_floor
      timers_wake_eq := unsentAfterSent_timersWake hCNB.timers_wake_eq }

/-- Transfer `ChangedDue` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedDue_unsent_of_emit {M Bf Rn Rw Ow Ls : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow Ls} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hclk_eq : s''.clock = s_emit.clock)
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hCR : ChangedRows mem laws config key s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2)
    (hCDue : ChangedDue mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedDue mem laws s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  have := ((hCR.slot_wf.connected hft)).max_lt_limit
  have issUna := (hCR.slot_wf.connected hft).iss_le_una
  have unaNext := (hCR.slot_wf.connected hft).una_le_next
  have nextMax := (hCR.slot_wf.connected hft).next_le_max
  have flight := (hCR.slot_wf.connected hft).send_room
  have nextBounds := unsentAfterSent_next_bounds (occ := occ) after nextMax
  have persist := unsentAfterSent_persist (occ := occ) nextMax
  have persist_of_no_progress (hle : (unsentAfterSent occ after).send.next.val ≤ after.send.una.val) :
      (unsentAfterSent occ after).timers.persist = after.timers.persist := by
    rcases persist with kept | ⟨_, advanced⟩
    · exact kept
    · exact (Nat.not_lt_of_ge hle advanced).elim
  refine
    { owed_conn_replies := fun _ => hCDue.owed_conn_replies hact_emit
      active_open_syn_due := fun _ syn nextIss => by
        rw [hclk_eq]
        apply hCDue.active_open_syn_due hact_emit syn
        apply UScalar.eq_of_val_eq
        have lower := nextBounds.1
        have newEq : (unsentAfterSent occ after).send.next.val = after.send.iss.val :=
          congrArg UScalar.val nextIss
        exact Nat.le_antisymm (lower.trans_eq newEq) (issUna.trans unaNext)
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
      unacked_retransmit_armed := fun _ hlt => by
        rw [hclk_eq]; exact hCDue.unacked_retransmit_armed hact_emit hlt
      zwp_armed := fun b _ window buffer => by
        rw [hclk_eq]
        refine ⟨?_, ?_⟩
        · intro unaEq
          have newEq : after.send.una.val = (unsentAfterSent occ after).send.next.val :=
            congrArg UScalar.val unaEq
          rw [persist_of_no_progress newEq.ge]
          apply (hCDue.zwp_armed b hact_emit window buffer).1
          apply UScalar.eq_of_val_eq
          exact Nat.le_antisymm unaNext (nextBounds.1.trans_eq newEq.symm)
        · intro starts
          have outstanding : after.send.una.val < after.send.max.val :=
            Nat.lt_of_lt_of_le starts nextBounds.2
          have first := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm_emit hft issUna
            (Nat.le_of_lt outstanding) (span_of_room flight)
          rw [ite_eq_left outstanding] at first
          exact (hCDue.unacked_rto_armed _ hact_emit first).2
      fin_queued_progress := fun _ queued => by
        rw [hclk_eq]
        rcases persist with kept | ⟨_, advanced⟩
        · simp only [TcpLayerTopInv.QueuedOutputTimer, TcpLayerTopInv.QueuedTimerArmed]
          rw [kept]
          exact hCDue.fin_queued_progress hact_emit queued
        · exact Or.inr (Or.inl (advanced.trans_le nextBounds.2))
      fin_queued_ready := fun _ => hCDue.fin_queued_ready hact_emit
      unsent_progress := fun _ connected notSyn queued allAcked => by
        simp only [TcpLayerTopInv.QueuedOutputTimer, TcpLayerTopInv.QueuedTimerArmed]
        rw [hclk_eq, persist_of_no_progress (nextBounds.2.trans_eq (congrArg UScalar.val allAcked).symm)]
        exact hCDue.unsent_progress hact_emit connected notSyn queued allAcked
      pending_reset_tracked := hCDue.pending_reset_tracked }

/-- `RowRecords` (`RowRecovery`, `RowReads`, `RowPathCong`, `RowSackCong`) is invariant
under the refusal cursor update (a refused send keeps its timer-resend frontier,
`lib.rs` `unsent_chosen`). -/
private theorem rowRecords_refusedRow {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (after : conn.Conn Bf Rn) (inc : Inc Msg)
    (h : RowRecords lwE after inc)
    (nextBounds : after.send.iss.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (hto : after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val) :
    RowRecords lwE (refusedRow after) inc :=
  ⟨TcpLayerTopRowRecovery.rowRecovery_frame h.1 [.sendNext]
    (by rr_parts_by [refusedRow, conn.Conn.send, conn.Conn.state, conn.Conn.congestion])
    TcpLayerTopRowRecovery.RFld.all (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f)
    (by
    rr_fields
    case r1 =>
      have old := h.1.r1
      refine ⟨fun f run pos => old.guard f run pos, fun f nx cnt pa nsa => ?_,
        fun f => old.report f, fun f run adv on => old.advised f run adv on,
        fun f run a z st => old.clock f run a z st⟩
      have nx' : (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) = after.incarnation.send.una := nx
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        rw [hrec] at nx'
        have lt := (h.1.resent_sync f).2.2.2.2 hrec
        exact absurd (congrArg UScalar.val nx') (Nat.ne_of_gt lt)
      | None => rw [hrec] at nx'; exact old.advice f nx' cnt pa nsa
      | Fast => rw [hrec] at nx'; exact old.advice f nx' cnt pa nsa
    case fast_gate =>
      intro hf
      obtain ⟨n, s, lm, fa⟩ := h.1.fast_gate hf
      refine ⟨fun hn => ?_, s, lm, fun hfa => ?_⟩
      · change (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) ≠ after.incarnation.send.max at hn
        change after.incarnation.congestion.recover.val + 1 = after.incarnation.send.max.val
        cases hr : after.incarnation.congestion.recovery <;> rw [hr] at hn
        all_goals first | exact absurd rfl hn | exact n hn
      · change after.incarnation.congestion.recovery = .Fast at hfa
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa hfa
        refine ⟨?_, f2, f3, f4, f5, f6⟩
        change (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) = after.incarnation.send.max
        rw [hfa]
        exact f1
    case go_back =>
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        exact TcpLayerTopRowRecovery.GoBackCover.of_full (by
          simp only [refusedRow, conn.Conn.send, hrec]; exact Nat.le_refl _)
      | None | Fast =>
        exact h.1.go_back.of_same id (by simp only [refusedRow, conn.Conn.send, hrec]) rfl []
          (by simp) (by simp)
    case go_back_pending =>
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        exact TcpLayerTopRowRecovery.GoBackPending.of_full (by
          simp only [refusedRow, conn.Conn.send, hrec]; exact Nat.le_refl _)
      | None | Fast =>
        exact h.1.go_back_pending.of_same id (by simp only [refusedRow, conn.Conn.send, hrec])
          rfl [] (by simp) (by simp) rfl),
   -- `unsentAfterSent` moves only SND.NXT (and the persist timer) of the row.
   TcpLayerTopRowReads.RowReads.frame h.2.1 [.sendNext] (by parts_same) [.persist] (by xparts_same)
     TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
     TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) (by
       reads_rest
       case syn_timers_quiet =>
         intro st
         obtain ⟨a0, p0, q0⟩ := h.2.1.syn_timers_quiet st
         refine ⟨a0, ?_, q0⟩
         dsimp only [refusedRow, conn.Conn.timers]
         split
         · rfl
         · exact p0
       case syn_recv_lost =>
         intro st
         obtain ⟨h1, h2⟩ := h.2.1.syn_recv_lost st
         refine ⟨h1, fun hl => ?_⟩
         rcases hl with hl | ⟨hnxt, hsa⟩
         · exact h2 (Or.inl hl)
         · have hlt := h1 hsa
           dsimp only [refusedRow, conn.Conn.send] at hnxt
           cases hrec : after.incarnation.congestion.recovery with
           | Timeout =>
             rw [hrec] at hnxt
             have := congrArg UScalar.val hnxt
             change after.send.max.val = after.send.iss.val at this
             omega
           | None | Fast =>
             rw [hrec] at hnxt
             exact h2 (Or.inr ⟨hnxt, hsa⟩)
       case syn_sent =>
         intro st
         have fresh := h.2.1.syn_sent st
         exact { fresh with
           rewound_timeout := fun hlt hnxt => by
             dsimp only [refusedRow, conn.Conn.send] at hnxt
             show after.incarnation.congestion.recovery = .Timeout
             cases hrec : after.incarnation.congestion.recovery with
             | Timeout => rfl
             | None | Fast =>
               rw [hrec] at hnxt
               have hto := fresh.rewound_timeout hlt hnxt
               change after.incarnation.congestion.recovery = .Timeout at hto
               rw [hrec] at hto
               exact hto }
       case timer_resend_cursor =>
         intro four t
         have o := h.2.1.timer_resend_cursor four t
         refine ⟨o.1, fun hlt => ?_⟩
         dsimp only [refusedRow, conn.Conn.send] at hlt
         have t' : after.incarnation.congestion.recovery = .Timeout := t
         rw [t'] at hlt
         exact absurd hlt (Nat.lt_irrefl _)
       case fw1_syn_cong =>
         intro state una
         obtain ⟨base, small⟩ := h.2.1.fw1_syn_cong state una
         refine ⟨⟨base.mss_eq, base.not_fast, base.prev_loss_zero, base.iw_cap⟩, fun loss => ?_⟩
         rcases loss with lost | ⟨next, synAck⟩
         · exact small (.inl lost)
         · dsimp only [refusedRow, conn.Conn.send] at next
           cases mode : after.incarnation.congestion.recovery with
           | Timeout =>
             rw [mode] at next
             have maxEq : after.send.max.val = after.send.iss.val := congrArg UScalar.val next
             have oldNext : after.send.next = after.send.iss :=
               UScalar.eq_of_val_eq (by obtain ⟨lo, hi⟩ := nextBounds; omega)
             exact small (.inr ⟨oldNext, synAck⟩)
           | None | Fast =>
             rw [mode] at next
             exact small (.inr ⟨next, synAck⟩)),
   ⟨h.2.2.1.path_sync, h.2.2.1.mss_path, h.2.2.1.path_floor⟩,
   ⟨h.2.2.2.sack_board, h.2.2.2.sack_right, h.2.2.2.sack_above, h.2.2.2.sack_hist, h.2.2.2.sack_crossed,
    fun four hf hmax => by
      cases hr : after.incarnation.congestion.recovery with
      | Timeout =>
        exact absurd hmax (Nat.not_lt.mpr (hto hr hf))
      | None =>
        have e : (refusedRow after).send.next = after.send.next := by
          show (match after.incarnation.congestion.recovery with
            | .Timeout => after.incarnation.send.max | _ => after.incarnation.send.next) = _
          rw [hr]
        rcases h.2.2.2.first_owed four hf hmax with h1 | ⟨n1, n2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n1, by rw [e]; exact n2⟩
      | Fast =>
        rcases h.2.2.2.first_owed four hf hmax with h1 | ⟨n1, -⟩
        · exact Or.inl h1
        · exact absurd hr n1⟩⟩

theorem rowRecords_unsentAfterSent {Bf Rn : Type} {occ : Bool}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (after : conn.Conn Bf Rn) (inc : Inc Msg)
    (h : RowRecords lwE after inc)
    (nextBounds : after.send.iss.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (hto : occ = true → after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val) :
    RowRecords lwE (unsentAfterSent occ after) inc := by
  cases occ
  · exact h
  · exact rowRecords_refusedRow after inc h nextBounds (hto rfl)

/-- Full `RecordsInv` preservation across a single-slot `Layer.unsent` `SlotStep`
`row' = unsentAfterSent occ after`,
discharging `RowPathCong` and `RowSackCong` unconditionally and reducing `RowRecovery`,
`RowReads`, and `ReopenKept` on `row'` to `after`. -/
theorem recordsInv_after_unsent {M Bf Rn Rw Ow Ls : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row after row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {tx : Tx} {more : SendMore}
    (hrow' : row' = unsentAfterSent occ after)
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
    (hkept : ReopenKept row after)
    (hmax : row.send.max.val ≤ after.send.max.val)
    (nextBounds : after.send.iss.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (hfirst : after.resend = .First →
      row.resend = .First ∧ after.send_cold.rxt = row.send_cold.rxt ∧
      after.congestion.recovery = row.congestion.recovery ∧
      after.congestion.mss = row.congestion.mss ∧
      after.send.next = row.send.next ∧ after.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false)
    (hto : occ = true → after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val) :
    RecordsInv laws s'' cs' := by
  subst hrow'
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
    rw [H.cs_nm]; simp
  obtain ⟨hrec0, hrd0, hp0, hs0⟩ := (hold at_ row H.slot).last inc hlast
  have hrec_after : RowRecords (runsLaw laws) after (Inc.appendOwn inc [.entry (.sent tx more)]) :=
    ⟨hrec_new hrec0, hrd_new hrd0,
      rowPathCong_after_emit hp0 hcore hpm hcm,
      rowSackCong_after_emit hs0 hcore hmax hfirst⟩
  exact recordsInv_after H hold
    (rowRecords_unsentAfterSent after _ hrec_after nextBounds hto)
    hkept

/-- Unconditional `RecordsInv` preservation when `Layer.unsent` runs on `.Nothing` or
`.Reset` (leaving `s''.rows = s'.rows` and `cs` unchanged). -/
theorem recordsInv_unsent_non_row {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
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
     (a.tsOk = true → (txs (p ++ [.sent tx])).any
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
theorem ackDeadlinesLive_of_recoverable {M Bf Rn Rw Ow Ls : Type}
    {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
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

end UnsentCondAndTimerRowUnsent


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
#print axioms sentCorePreserved_unsentAfterSent
#print axioms toHostLog_unsentSeg_eq_emitCallsEvs
#print axioms ackDeferredBelow_snoc_unsentSeg_iff
#print axioms ackDeferredBelow_snoc_emitCallsEvs_iff
#print axioms rowMatchesInc_of_toHostLog_eq
#print axioms rowMatchesInc_unsent_of_emit
#print axioms changedRows_unsent_of_emit
#print axioms changedNotBefore_unsent_of_emit
#print axioms changedDue_unsent_of_emit
#print axioms rowRecords_unsentAfterSent
#print axioms recordsInv_after_unsent
#print axioms recordsInv_unsent_non_row
#print axioms send_of_with_tos_hop
#print axioms sendOk_and_validExtra_of_validTraceUntimed
#print axioms ackDeadlinesLive_of_recoverable

end TcpLayerTopTimersRowUnsentCond
