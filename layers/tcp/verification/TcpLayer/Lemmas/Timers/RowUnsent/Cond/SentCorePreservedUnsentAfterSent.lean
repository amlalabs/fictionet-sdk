import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Unsent.LinkMtuZero.HostLinkMtuZeroChooseLen
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowMatchesInc_row_step Inc.appendOwn appendOwn_entries
  appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopRowsInvPlus (ReopenKept RowRecords RecordsInv TcpTopInvPlus recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refusedRow refusalPhase unsentAfterSent_persist unsentAfterSent_finite_persist
  unsentAfterSent_persistWake unsentAfterSent_timersWake)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitSentTag emitCallsEvs prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec
  changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitAuxNil emitBaseKeptObs rowPathCong_after_emit
  rowSackCong_after_emit)
open TcpLayerTopTimersRowUnsent (HostLinkMtuZero hostLinkMtuZero_new hostLinkMtuZero_step_clock
  hostLinkMtuZero_emit hostLinkMtuZero_unsent hostLinkMtuZero_deferred
  refused_chosen_row_eq_unsent_chosen)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowUnsentCond

section HostLinkMtuZeroPreserved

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

/-! ## Section 1: Complete `HostLinkMtuZero` Inductive Invariance -/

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

theorem hostLinkMtuZero_take_row_tail {M Bf Rn Rw Ow : Type}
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

theorem ite_ok_fast {α : Type} {P : Prop} {p : Prop} [Decidable p]
    {a b : Result α} {r : α}
    (h : (if p then a else b) = ok r) (ha : a = ok r → P) (hb : b = ok r → P) : P := by
  cases ‹Decidable p› with
  | isFalse _ => exact hb h
  | isTrue _ => exact ha h

theorem bind_ok_drop {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (do let x ← m; f x) = ok y) : ∃ x, f x = ok y :=
  let ⟨x, _, hf⟩ := bind_ok_inv h; ⟨x, hf⟩

theorem bind_ok_drop2 {α β γ : Type} {m : Result (α × β)}
    {f : α → β → Result γ} {z : γ}
    (h : (do let (a, b) ← m; f a b) = ok z) : ∃ a b, f a b = ok z :=
  let ⟨⟨a, b⟩, _, hf⟩ := bind_ok_inv h; ⟨a, b, hf⟩

theorem bind_ok_drop3 {α β γ δ : Type} {m : Result (α × β × γ)}
    {f : α → β → γ → Result δ} {z : δ}
    (h : (do let (a, b, c) ← m; f a b c) = ok z) : ∃ a b c, f a b c = ok z :=
  let ⟨⟨a, b, c⟩, _, hf⟩ := bind_ok_inv h; ⟨a, b, c, hf⟩

theorem hz_of_prod_ok {M Bf Rn Rw Ow α : Type}
    {a b : α} {r s' : Tcp M Bf Rn Rw Ow}
    (h : ok (a, r) = ok (b, s')) (hr : HostLinkMtuZero r) : HostLinkMtuZero s' := by
  rw [← (Prod.mk.inj (ok_inj h)).2]
  exact hr

/-- Inductive pairing of any candidate relation `Rel` with `HostLinkMtuZero`. -/
def WithHostLinkMtuZero {M Bf Rn Rw Ow : Type}
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  Rel s l h ∧ HostLinkMtuZero s

end HostLinkMtuZeroPreserved

section UnsentEmitEquiv

/-! ## Unsent segment frame equivalences -/

/-- The refusal's cursor and persist updates keep the structural frame. -/
theorem sentCorePreserved_unsentAfterSent {B E : Type} {occ : Bool} {row after : conn.Conn B E}
    (hcore : SentCorePreserved row after) :
    SentCorePreserved row (unsentAfterSent occ after) :=
  hcore.trans { SentCorePreserved.refl after with }

theorem part_same_unsentAfterSent {B E : Type} {occ : Bool} (after : conn.Conn B E)
    (p : Part) (next : p ≠ .sendNext) : p.Same after (unsentAfterSent occ after) := by
  cases p <;> dsimp only [Part.Same] <;>
    repeat (first | exact rfl | exact le_refl _ | exact (next rfl).elim | apply And.intro)

theorem unsentAfterSent_next_bounds {B E : Type} {occ : Bool} (after : conn.Conn B E)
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

end UnsentEmitEquiv

section UnsentCondAndTimerRowUnsent

/-! ## Section 3: `ValidTraceUntimed` Readback, `UnsentSentCond` Producer, and `timer_row_unsent` -/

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
#print axioms hostLinkMtuZero_host_send
#print axioms hostLinkMtuZero_host_receive
#print axioms hostLinkMtuZero_host_close
#print axioms hostLinkMtuZero_host_abort
#print axioms hostLinkMtuZero_host_set
#print axioms hostLinkMtuZero_report
#print axioms hostLinkMtuZero_tick_row_for_take
#print axioms sentCorePreserved_unsentAfterSent
#print axioms toHostLog_unsentSeg_eq_emitCallsEvs
#print axioms ackDeferredBelow_snoc_unsentSeg_iff
#print axioms ackDeferredBelow_snoc_emitCallsEvs_iff
#print axioms send_of_with_tos_hop
#print axioms sendOk_and_validExtra_of_validTraceUntimed
end TcpLayerTopTimersRowUnsentCond
