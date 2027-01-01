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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Emit.Retrans.Fresh
import TcpLayer.Lemmas.Emit.Retrans.Probe
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit from nothing outstanding: the zero-window probe clock

`fresh_probe`: clause 3 of `retrans_sync` after a send that puts sequence space outstanding from
nothing outstanding. Before our SYN is acknowledged the probe clock is off (`IdleProbeFar`), on the
row and in the specification. Past it the send starts the clock (`fresh_probe_past_syn`): it is off, or it is
the clock of the empty probes, unless a first segment put off has started it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_entries)
open TcpLayerTopTimersRowEmit (rowSendMore)
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitRetransFreshProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- Past our SYN the first segment that leaves nothing outstanding behind it takes SND.UNA and is no SYN: the
specification counts it as sent into the closed window, and `Conn::sent` starts the probe clock for it. -/
theorem fresh_probe_counted
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (past : row.send.una ≠ row.send.iss) (idle : row.send.max.val = row.send.una.val)
    (grows : row'.send.una.val < row'.send.max.val) :
    (s'.built.plan.flags &&& arrive.SYN) = 0#u8 ∧ s'.built.plan.seq.val < end1.val ∧
      s'.built.plan.seq.val ≤ row.send.una.val ∧ row.send.una.val < end1.val := by
  obtain ⟨atUna, long, -, -⟩ := TcpLayerTopEmitRetransFresh.stream_occupies C idle grows
  have length := TcpLayerTopEmitRetransFresh.segLen_end C
  refine ⟨(TcpLayerTopEmitRetransProbe.synMask_zero_iff _).mpr (Bool.eq_false_iff.mpr fun syn => ?_), by omega, by omega,
    by omega⟩
  exact past (UScalar.eq_of_val_eq (atUna.symm.trans (congrArg UScalar.val (C.hff.syn_at_iss syn).1)))

/-- **Clause 3 of `retrans_sync`, fresh stall, past our SYN**: the send starts the probe clock, unless a first segment
put off has started it. The clock of the empty probes gives way to it. -/
theorem fresh_probe_past_syn
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (past : row.send.una ≠ row.send.iss) (idle : row.send.max.val = row.send.una.val)
    (grows : row'.send.una.val < row'.send.max.val) (closed : row.send.window = 0#u64) :
    rtoProbeSince inc.agreed (entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)])
        (UInt32.ofNat row.send.una.val) =
      (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val) := by
  have unaMax : row.send.una = row.send.max := (UScalar.eq_of_val_eq idle).symm
  have issMax : row.send.iss.val < row.send.max.val := by
    have : row.send.iss.val ≤ row.send.una.val := C.ready.iss_una
    have : row.send.una.val ≠ row.send.iss.val := fun e => past (UScalar.eq_of_val_eq e)
    omega
  obtain ⟨-, una, next, -, -⟩ := C.hrm0.snd_sync C.hft issMax
  have still : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
    change earliestOutstanding inc.agreed inc.proto = none
    simp [earliestOutstanding, una, next, idle]
  have cond := fresh_probe_counted C past idle grows
  have counted := (TcpLayerTopEmitRetransProbe.probe_cond_iff C closed).mpr cond
  have sent : (probeTransmissions inc.agreed (entries inc.log ++
      [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)]) (UInt32.ofNat row.send.una.val)).2 =
      some row.now.val := by
    obtain ⟨net, -, -, read⟩ :=
      (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc (by rw [C.hcs_nm]; simp)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, events⟩ := read.2.2.2.2.1
    have before := TcpLayerTopTimersTickDeferredReceipt.probeTransmissions_zero_of_earliest_none
      (entries inc.log) events still
    change probeTransmissions inc.agreed (entries inc.log) (sndState inc.agreed inc.proto).una = (0, none) at before
    rw [una] at before
    rw [TcpLayerTopTimersRowEmitActive.probeTransmissions_snoc_sent, before,
      show proj (entries inc.log) = inc.proto from rfl]
    simp only [counted, ↓reduceIte, Option.none_or, C.hnow]
    rfl
  simp only [Bool.and_eq_true] at counted
  have since := TcpLayerTopEmitRetransProbe.probe_since_sent C (C.hcore.send_una_eq ▸ grows)
  simp only [closed, cond, true_and] at since
  have nowFar : row.now ≠ seq.FAR := fun e => C.hclock_far.ne (by rw [← C.hnow, e])
  have started (free : TcpEffect.NoResendClock row) : row'.retrans.probe_since = row.now := since.trans (ite_eq_left free)
  have timeWait : row.state ≠ .TimeWait := C.ready.occupied_not_time_wait
    (C.hcur.end_ne.mp fun e => (cond.2.1.trans_eq (congrArg UScalar.val e)).false)
  have probes := C.hrm0.window_probe_sync
  have handoffs := C.hrecRow.handoff_sync C.hft unaMax
  rw [rtoProbeSince, deferredRtoOrigin_snoc_plain _ _ _ _ (isWindowProbe_false_of_streamSend counted.1.2), sent]
  cases handoff : row.retrans.first_handoff with
  | None =>
    have free : TcpEffect.NoResendClock row := or_iff_not_imp_right.mpr fun unprobed => by
      have stall := probes.stall C.hft timeWait ⟨counted.1.1.1, by rw [still]; rfl⟩
      have clock := stall.first.symm.trans (stall.unprobed handoff (not_not.mp unprobed))
      by_contra runs
      rw [ite_eq_right runs] at clock
      cases clock
    simp [handoffs.2 handoff, started free, nowFar]
  | Deferred =>
    obtain ⟨origin, found, seqEq, -⟩ := handoffs.1 handoff
    have clock : origin.probe = if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val :=
      ((C.hrecRow.deferred_origin C.hft).idle_probe_sync C.hft unaMax handoff origin found).trans
        (ite_eq_left ⟨past, closed⟩)
    by_cases off : row.retrans.probe_since = seq.FAR
    · simp [found, seqEq, clock, off, started (.inl off), nowFar, Option.filter_some]
    · have unprobed : row.retrans.probe_ms = 0#u64 := by
        by_contra runs
        cases handoff.symm.trans ((probes.asks C.hft timeWait).handoff runs)
      have kept : row'.retrans.probe_since = row.retrans.probe_since :=
        since.trans (ite_eq_right (not_or.mpr ⟨off, not_not.mpr unprobed⟩))
      simp [found, seqEq, clock, off, kept, Option.filter_some]

/-- **Clause 3 of `retrans_sync`, fresh stall**: the zero-window probe clock. -/
theorem fresh_probe
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val)
    (hlt' : row'.send.una.val < row'.send.max.val) :
    row'.send.window = 0#u64 →
      rtoProbeSince
          (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed
          (entries (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log)
          (UInt32.ofNat row'.send.una.val) =
        (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val) := by
  intro hw'
  have hw0 : row.send.window = 0#u64 := C.hcore.send_window_eq.symm.trans hw'
  have huna' : row'.send.una = row.send.una := C.hcore.send_una_eq
  have hidle : row.send.una = row.send.max := (UScalar.eq_of_val_eq hmu).symm
  have hent : entries (Inc.appendOwn inc
      [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log =
      entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)] := by
    rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc
      [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed =
      inc.agreed := rfl
  rw [hent, hag, huna']
  by_cases hsa : row.send.una = row.send.iss
  case neg => exact fresh_probe_past_syn C hsa hmu hlt' hw0
  have hps := TcpLayerTopEmitRetransProbe.probe_since_sent C (huna' ▸ hlt')
  have hiu := C.ready.iss_una
  have hfar := (C.hrecRow.deferred_origin C.hft).idle_probe_far C.hft hidle hsa
  have hkeep : row'.retrans.probe_since = row.retrans.probe_since := by
    rw [hps]
    refine ite_eq_right fun h => ?_
    have hat : s'.built.plan.seq.val = row.send.una.val := by
      have := TcpLayerTopEmitRetransProbe.una_le_seq C h.2.2.1
      omega
    have hlt := TcpLayerTopEmitRetransProbe.iss_lt_una_of_occupies C h.2.1 h.2.2.1 hat
    rw [hsa] at hlt
    exact Nat.lt_irrefl _ hlt
  have unacked : (sndState inc.agreed inc.proto).synAcked = false := by
    by_cases hm : row.send.iss.val < row.send.max.val
    · obtain ⟨-, -, -, hsyn, -⟩ := C.hrm0.snd_sync C.hft hm
      rw [hsyn, hsa]
      simp
    · have heq : row.send.max.val = row.send.iss.val := by omega
      exact TcpProtoSpec.sndState_synAcked_false_of_ourSyns_nil _ _
        (C.hrm0.unsent_syn_no_syns C.hft heq).1
  have unacked' : (sndState inc.agreed (proj (entries inc.log ++
      [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)]))).synAcked = false := by
    rw [TcpLayerTopRowRecovery.proj_snoc_sent, TcpLayerTopTimersSendRfc.sndState_synAcked_snoc_sent]
    exact unacked
  rw [TcpLayerTopHandshakeSynSentCrossingSync.rtoProbeSince_none_syn_unacked _ unacked', hkeep, hfar]
  simp

end TcpLayerTopEmitRetransFreshProbe
