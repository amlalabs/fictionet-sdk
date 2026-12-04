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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Unsent.LinkMtuZero.HostLinkMtuZeroChooseLen
import TcpLayer.Lemmas.Timers.RowUnsent.Cond.SentCorePreservedUnsentAfterSent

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

end HostLinkMtuZeroPreserved

section UnsentEmitEquiv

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

#print axioms hostLinkMtuZero_host_open_active
#print axioms hostLinkMtuZero_host_open_passive
#print axioms hostLinkMtuZero_host_call
#print axioms hostLinkMtuZero_api_call
#print axioms hostLinkMtuZero_take_general
#print axioms hostLinkMtuZero_take
#print axioms hostLinkMtuZero_take_with_ce
#print axioms hostLinkMtuZero_arrive
#print axioms recordsInv_unsent_non_row
end TcpLayerTopTimersRowUnsentCond
