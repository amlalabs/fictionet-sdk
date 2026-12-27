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
import TcpLayer.Lemmas.Emit.Retrans.Probe
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Sync.CrossingRetransSync
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.DeferredReceipt.Stall
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit from nothing outstanding: the zero-window probe clock

`fresh_probe_of_idle_far`: clause 3 of `retrans_sync` after a send that puts data outstanding
from nothing outstanding, from the fact `idleFar` that an idle row (SND.UNA = SND.MAX) facing a
zero window with no hand-off pending, or with our SYN unacknowledged, has its probe clock off. With a hand-off
pending past our SYN the deferred origin carries the clock (`idle_probe_sync`); its second case,
an origin started at `FAR`, is ruled out by the log's times, which are below the host clock and
so below `FAR`. -/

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
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

theorem fresh_probe_of_idle_far
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val)
    (idleFar : row.send.una = row.send.max →
      ((row.send.window = 0#u64 ∧ row.retrans.first_handoff = .None) ∨
        row.send.una = row.send.iss) →
      row.retrans.probe_since = seq.FAR) :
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
  have hps := TcpLayerTopEmitRetransProbe.probe_since_sent C
  have hiff := TcpLayerTopEmitRetransProbe.probe_cond_iff C hw0
  have hnow : row.now ≠ seq.FAR := fun e => by
    have h := C.hclock_far
    rw [← C.hnow, e] at h
    exact Nat.lt_irrefl _ h
  have hiu := C.ready.iss_una
  by_cases hsa : row.send.una = row.send.iss
  · -- Our SYN unacknowledged: no zero-window regime, and the probe clock stays off.
    have hfar := idleFar hidle (Or.inr hsa)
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
  · -- Past our SYN.
    have hlt : row.send.iss.val < row.send.una.val := by
      have hne : row.send.una.val ≠ row.send.iss.val := fun h => hsa (UScalar.eq_of_val_eq h)
      omega
    have hissMax : row.send.iss.val < row.send.max.val := by omega
    obtain ⟨-, hsu, hsn, -, -⟩ := C.hrm0.snd_sync C.hft hissMax
    obtain ⟨net0, -, -, het0⟩ :=
      (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc (by rw [C.hcs_nm]; simp)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := het0.2.2.2.2.1
    have hnoflight : earliestOutstanding inc.agreed (proj (entries inc.log)) = none := by
      change earliestOutstanding inc.agreed inc.proto = none
      unfold earliestOutstanding
      dsimp only
      rw [hsu, hsn, hmu]
      simp
    have hzero := TcpLayerTopTimersTickDeferredReceipt.probeTransmissions_zero_of_earliest_none
      (entries inc.log) hevok hnoflight
    change probeTransmissions inc.agreed (entries inc.log) (sndState inc.agreed inc.proto).una =
      (0, none) at hzero
    rw [hsu] at hzero
    -- The probe count after the send: this send's time when it is a counted probe, none else.
    have hcount : (probeTransmissions inc.agreed (entries inc.log ++
        [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)])
        (UInt32.ofNat row.send.una.val)).2 =
        (if (zeroWindowRegime inc.agreed inc.proto &&
            !(emitTx s' row inc hd out' seg).seg.header.flags.syn &&
            streamSend inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg &&
            occupies (emitTx s' row inc hd out' seg).seg (UInt32.ofNat row.send.una.val)) = true
          then some row.now.val else none) := by
      rw [TcpLayerTopTimersRowEmitActive.probeTransmissions_snoc_sent,
        show proj (entries inc.log) = inc.proto from rfl, hzero]
      have ht : (emitTx s' row inc hd out' seg).t = row.now.val := by
        show s'.clock.val = row.now.val
        rw [C.hnow]
      split <;> simp [ht]
    -- With the clock off before, the native clock is this send's time exactly when it counts.
    have offCase : row.retrans.probe_since = seq.FAR →
        (probeTransmissions inc.agreed (entries inc.log ++
          [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)])
          (UInt32.ofNat row.send.una.val)).2 =
        (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val) := by
      intro hfar
      rw [hcount]
      by_cases hc : (zeroWindowRegime inc.agreed inc.proto &&
          !(emitTx s' row inc hd out' seg).seg.header.flags.syn &&
          streamSend inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg &&
          occupies (emitTx s' row inc hd out' seg).seg (UInt32.ofNat row.send.una.val)) = true
      · obtain ⟨h1, h2, h3, h4⟩ := hiff.mp hc
        have hnew : row'.retrans.probe_since = row.now := by
          rw [hps]
          exact ite_eq_left ⟨hw0, h1, h2, h3, h4, hfar⟩
        rw [ite_eq_left hc, hnew, ite_eq_right hnow]
      · have hoff : row'.retrans.probe_since = seq.FAR := by
          rw [hps, hfar]
          refine ite_eq_right fun h => absurd (hiff.mpr ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩) hc
        rw [ite_eq_right hc, hoff]
        simp
    unfold rtoProbeSince
    rw [TcpLayerTopRowsInvPlusClose.deferredRtoOrigin_snoc_sent]
    have dinv := C.hrecRow.deferred_origin C.hft
    cases hfh : row.retrans.first_handoff with
    | None =>
      rw [(C.hrecRow.handoff_sync C.hft hidle).2 hfh]
      exact offCase (idleFar hidle (Or.inl ⟨hw0, hfh⟩))
    | Deferred =>
      obtain ⟨o, ho, hoseq, -⟩ := (C.hrecRow.handoff_sync C.hft hidle).1 hfh
      rw [ho]
      have hsel : (some o).filter (fun o => o.seq == UInt32.ofNat row.send.una.val) = some o := by
        simp [hoseq]
      rw [hsel]
      have hprobe : o.probe =
          (if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val) := by
        rcases dinv.idle_probe_sync C.hft hidle hfh o ho with typed | ⟨hpf, -, -⟩
        · rw [typed]
          exact ite_eq_left ⟨hsa, hw0⟩
        · exfalso
          obtain ⟨h0, hrel⟩ := C.hrelE
          have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ s'.clock.val :=
            hrel.clock_inv.host_time_le
          have htime := TcpLayerTopRecoverable.entries_time_le_of_hostReads C.hR htimeH
            C.hrm0.in_names inc (by rw [C.hcs_nm]; simp)
          obtain ⟨e, he, het⟩ :=
            TcpLayerTopOpenGoRowRecords.deferredRtoOrigin_probe_time _ _ o ho _ hpf
          have hle := htime e he
          have hfarV := C.hclock_far
          omega
      simp only [Option.bind_some, hprobe]
      by_cases hfar : row.retrans.probe_since = seq.FAR
      · simp only [hfar, ↓reduceIte, Option.none_or]
        exact offCase hfar
      · have hkeep : row'.retrans.probe_since = row.retrans.probe_since := by
          rw [hps]
          exact ite_eq_right fun h => hfar h.2.2.2.2.2
        simp [hfar, hkeep]

end TcpLayerTopEmitRetransFreshProbe
