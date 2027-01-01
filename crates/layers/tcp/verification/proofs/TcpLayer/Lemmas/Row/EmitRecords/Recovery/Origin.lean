import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Row.Recovery.ProbeApart
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowEmitRecordsRecoveryOrigin: `RowRecovery.retrans_origin_sync` across a row emit

With data outstanding after the emit, SND.UNA is the oldest RTO position, the native `una_since`
is its ordinary RTO origin and the native count is the counted expiries, saturated.

* Data outstanding before the send: `Conn::sent` keeps `una_since` and the count
  (under the ECN hold too), and the spec keeps the stall (`retrans_origin_sync_sent_flight`).
* Nothing outstanding before, a deferred first handoff: the stall began at the deferral; the send
  keeps it on both sides (`handoff_sync`).
* Nothing outstanding before, no deferred handoff: the row's timer is stopped or the ECN hold is
  on (`unheld_deferred`), so the send restarts the stall at `now` with count 0; the spec's stall
  is the row's `stalledSince` (`retrans_sync` after the emit) and no expiry is counted (there was
  no RTO position before). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowRecovery (RowRecovery)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Emit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

/-- The changed row's flight is within the slot bound after the emit (`post_slot`). -/
theorem emit_flight_bound (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (hf' : HasFourTuple row'.state) :
    row'.incarnation.send.max.val - row'.incarnation.send.una.val ≤ 1073741826 := by
  have hrm' := C.hrm'
  have hb := C.hbase
  have htx := C.htx
  have hmore := C.hmore
  subst htx hmore
  have cr := (hb.post_slot hrm').1
  have w_ft := cr.slot_wf.connected
  exact (span_of_room (w_ft hf').send_room)

/-- **`RowRecovery.retrans_origin_sync` across the emit.** -/
theorem emit_retrans_origin_sync (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
    earliestRtoPosition (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
        (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log) =
        some (UInt32.ofNat row'.send.una.val) ∧
    ordinaryRtoStallSince (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
        (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)
        (UInt32.ofNat row'.send.una.val) = some row'.retrans.retry_since.val ∧
    row'.retrans.retransmissions.val =
      min (retransmissionTimeouts (Inc.appendOwn inc [.entry (.sent tx more)]).agreed
        (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)
        (UInt32.ofNat row'.send.una.val)) U8.max := by
  intro hf' hfl'
  have hent : entries (Inc.appendOwn inc [.entry (.sent tx more)]).log =
      entries inc.log ++ [.sent tx more] := by rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc [.entry (.sent tx more)]).agreed = inc.agreed := rfl
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hiss : row'.incarnation.send.iss = row.incarnation.send.iss := C.hcore.send_iss_eq
  have issUna : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
  have unaMax : row.incarnation.send.una.val ≤ row.incarnation.send.max.val := C.ready.una_max
  change row'.incarnation.send.una.val < row'.incarnation.send.max.val at hfl'
  -- the oldest outstanding position after the emit is SND.UNA
  have heo' : earliestOutstanding inc.agreed (proj (entries inc.log ++ [.sent tx more])) =
      some (UInt32.ofNat row'.send.una.val) := by
    have e := TcpLayerTopTimersTickRow.earliestOutstanding_of_row C.hrm' hf'
      (by rw [hiss, hu]; exact issUna) (Nat.le_of_lt hfl') (emit_flight_bound C hf')
    rw [ite_eq_left hfl'] at e
    change earliestOutstanding inc.agreed (proj (entries (Inc.appendOwn inc
      [.entry (.sent tx more)]).log)) = _ at e
    rw [hent] at e
    exact e
  have hpos' : earliestRtoPosition inc.agreed (entries inc.log ++ [.sent tx more]) =
      some (UInt32.ofNat row'.send.una.val) := by
    simp only [earliestRtoPosition, heo', Option.some_or]
  have hcnt' : retransmissionTimeouts inc.agreed (entries inc.log ++ [.sent tx more])
      (UInt32.ofNat row'.send.una.val) =
      retransmissionTimeouts inc.agreed (entries inc.log) (UInt32.ofNat row'.send.una.val) :=
    retransmissionTimeouts_snoc_first_deferred_send _ _ _ tx more heo'
  obtain ⟨reset, keep⟩ := sent_stall_cases _ _ _ _ s'.clock row row' s'.built C.hsent (h.probe_apart C.hrm0 C.hfour)
  rw [hag, hent, hpos', hcnt']
  by_cases hfl : row.incarnation.send.una.val < row.incarnation.send.max.val
  · -- data outstanding before the send
    have k := keep (Or.inl (fun e => by
      have := congrArg UScalar.val e; omega))
    have r := TcpLayerTopRowRecovery.retrans_origin_sync_sent_flight (inc' :=
      Inc.appendOwn inc [.entry (.sent tx more)]) (es := []) h (fun _ => C.hfour) hfl
      (by rw [← TcpLayerTopRowRecovery.proj_snoc_sent (entries inc.log) tx more, ← hu]; exact heo')
      hu k.1 (k.2 (.inl hfl')) rfl (by rw [hent]) (by intro e he; cases he) hf'
    rw [hag, hent, hpos'] at r
    rw [hcnt'] at r
    exact ⟨rfl, r.2.1, r.2.2⟩
  · have hidle : row.send.una = row.send.max := by
      apply UScalar.eq_of_val_eq
      change row.incarnation.send.una.val = row.incarnation.send.max.val
      omega
    -- something occupied: the send put data outstanding
    have occ : 0 < s'.built.plan.text.val ∨
        (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8 := by
      by_contra hno
      have hend1 : end1 = s'.built.plan.seq := by
        by_contra hne; exact hno (C.hcur.end_ne.mp hne)
      have hm := C.hcur.max_val
      have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
        C.ready.plan_facts.seq_le_max
      rw [hend1] at hm
      rw [hu, hm] at hfl'
      omega
    cases hfh : row.retrans.first_handoff with
    | None =>
      have hND : deferredRtoOrigin inc.agreed (entries inc.log) = none :=
        (h.handoff_sync C.hfour hidle).2 hfh
      have farHold : row.incarnation.timers.retransmit = seq.FAR ∨
          row.incarnation.ecn.timer_hold = true := by
        by_contra hn
        rw [not_or] at hn
        have d := (h.deferred_origin C.hfour).unheld_deferred
          (fun e => by have hf := C.hfour; rw [e] at hf; exact hf)
          (fun e => by have hf := C.hfour; rw [e] at hf; exact hf)
          (C.ready.occupied_not_time_wait occ) hidle hn.1 (by simpa using hn.2)
        rw [hfh] at d
        cases d
      have r := reset ⟨hfh, farHold, hidle.symm, occ⟩
      have grows : row.incarnation.send.max.val < row'.incarnation.send.max.val := by
        have same : row.incarnation.send.una.val = row.incarnation.send.max.val :=
          congrArg UScalar.val hidle
        rwa [hu, same] at hfl'
      rw [C.hcur.max_val] at grows
      have endGrows : row.incarnation.send.max.val < end1.val := by
        by_contra notLarger
        rw [Nat.max_eq_right (Nat.le_of_not_gt notLarger)] at grows
        exact Nat.lt_irrefl _ grows
      rw [C.hcur.end_val] at endGrows
      have hst := (C.hrm'.retrans_sync hf' hfl').1
      rw [hent, r.2.2 endGrows, ← r.1] at hst
      have hwf := (C.hRowsP.1.slot_wf at_ row C.hslot).connected C.hfour
      have eo0 := TcpLayerTopTimersTickRow.earliestOutstanding_of_row C.hrm0 C.hfour issUna unaMax
        (span_of_room hwf.send_room)
      rw [ite_eq_right hfl] at eo0
      have noPos : earliestRtoPosition inc.agreed (entries inc.log) ≠
          some (UInt32.ofNat row'.send.una.val) := by
        change (earliestOutstanding inc.agreed inc.proto).or _ ≠ _
        rw [eo0, hND]
        simp
      refine ⟨rfl, ?_, ?_⟩
      · rw [ordinaryRtoStallSince,
          deferredRtoOrigin_snoc_plain _ _ _ _ (isWindowProbe_false_of_position hpos'), hND]
        simpa using hst
      · rw [retransmissionTimeouts_of_no_position _ _ _ noPos]
        change row'.incarnation.retrans.retransmissions.val = _
        rw [r.2.1]
        rfl
    | Deferred =>
      obtain ⟨o, ho, hseq, htime, _, hcount⟩ := (h.handoff_sync C.hfour hidle).1 hfh
      have k := keep (Or.inr hfh)
      refine ⟨rfl, ?_, ?_⟩
      · rw [ordinaryRtoStallSince,
          deferredRtoOrigin_snoc_plain _ _ _ _ (isWindowProbe_false_of_position hpos'), ho]
        have hsq : (o.seq == UInt32.ofNat row'.send.una.val) = true := by
          rw [hseq]
          change (UInt32.ofNat row.incarnation.send.una.val ==
            UInt32.ofNat row'.incarnation.send.una.val) = true
          rw [hu]
          simp
        have htime' : o.time = row.incarnation.retrans.retry_since.val := htime
        change _ = some row'.incarnation.retrans.retry_since.val
        rw [k.1, ← htime']
        simp [Option.filter, hsq]
      · change row'.incarnation.retrans.retransmissions.val = _
        rw [k.2 (.inl hfl'), hu]
        exact hcount

end Emit

#print axioms sent_stall_cases
#print axioms emit_retrans_origin_sync

end TcpLayerTopRowEmitRecords
