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
import TcpLayer.Lemmas.Emit.Retrans.Fresh
import TcpLayer.Lemmas.Emit.Retrans.StallIdle
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Row.Recovery.ProbeApart
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Row.Recovery.R1.Sent
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit from nothing outstanding: the R1 mark

With nothing outstanding before the send:

* `una_not_outstanding`: SND.UNA is not outstanding in the specification's send state (SND.NXT
  is SND.MAX = SND.UNA, or our SYN has not gone and ISS is not chosen).
* `una_after`: after the send, SND.UNA of the specification's send state, once ISS is chosen,
  is the row's SND.UNA (kept by a send, or our SYN fixing it at its sequence number).
* `rto_position_after`: a first segment the layer below deferred is still the oldest RTO position
  after its first wire send.
* `fresh_r1`: the R1 mark after the send. With no deferred first handoff `Conn::sent` clears it
  (`sent_advised_cases`; the timer is stopped or held, `unheld_deferred`). With a deferred first
  handoff it is kept and the report is in the held segment's stall (`R1Advised`), which runs
  across the send (`sameR1Stall_snoc_sent`). -/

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

namespace TcpLayerTopEmitRetransFreshR1

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- With nothing outstanding, SND.UNA is not outstanding in the specification's send state. -/
theorem una_not_outstanding
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) :
    outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) = false := by
  have hiu := C.ready.iss_una
  by_cases hlt : row.send.iss.val < row.send.una.val
  · obtain ⟨_, huna, hnxt, _⟩ := C.hrm0.snd_sync C.hft (by omega)
    cases ho : outstanding (sndState inc.agreed inc.proto) (UInt32.ofNat row.send.una.val) with
    | false => rfl
    | true =>
      rw [TcpLayerTopRowRecoveryKarnOnce.outstanding_iff, huna, hnxt, hmu] at ho
      simp at ho
  · have heq : row.send.max.val = row.send.iss.val := by omega
    have hsyns := (C.hrm0.unsent_syn_no_syns C.hft heq).1
    have hnone := TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) _ hsyns
    simp [outstanding, hnone]

/-- After the send, SND.UNA of the specification's send state, once ISS is chosen, is the row's. -/
theorem una_after
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    (sndState inc.agreed (inc.proto ++ [.sent (emitTx s' row inc hd out' seg)])).iss.isSome = true →
      (sndState inc.agreed (inc.proto ++ [.sent (emitTx s' row inc hd out' seg)])).una =
        UInt32.ofNat row.send.una.val := by
  intro hsome
  obtain ⟨hseqU, _, hss, _⟩ := TcpLayerTopEmitRetransFresh.stream_occupies C hmu hlt'
  have hiu := C.ready.iss_una
  cases hi : (sndState inc.agreed inc.proto).iss with
  | some i =>
    rw [TcpLayerTopEmitRetransStallIdle.una_snoc_sent hi]
    by_cases hlt : row.send.iss.val < row.send.una.val
    · exact (C.hrm0.snd_sync C.hft (by omega)).2.1
    · have heq : row.send.max.val = row.send.iss.val := by omega
      have hsyns := (C.hrm0.unsent_syn_no_syns C.hft heq).1
      rw [TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil (a := inc.agreed) _ hsyns] at hi
      cases hi
  | none =>
    have hseg : (emitTx s' row inc hd out' seg).seg = seg := rfl
    simp only [streamSend, Bool.and_eq_true, Bool.not_eq_true'] at hss
    obtain ⟨hrst, hka⟩ := hss
    cases hs : seg.header.flags.syn with
    | false =>
      rw [TcpLayerTopEmitRetransStallIdle.sndState_snoc_sent_same (Or.inr ⟨hi, by rw [hseg]; exact hs⟩),
        hi] at hsome
      cases hsome
    | true =>
      have hlen := TcpLayerTopRowRecoveryKarnOnce.segLen_le_of_encodes C.hencs
      rw [(TcpLayerTopEmitRetransStallIdle.syn_snoc_sent (t := emitTx s' row inc hd out' seg) hi
        hrst hka hs hlen).1]
      show seg.header.seq = _
      rw [C.hseq, hseqU]

/-- **A deferred first segment is still the oldest RTO position after its first wire send.** -/
theorem rto_position_after
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val)
    (o : DeferredSend) (ho : deferredRtoOrigin inc.agreed (entries inc.log) = some o)
    (hos : o.seq = UInt32.ofNat row.send.una.val) (more : SendMore) :
    earliestRtoPosition inc.agreed
        (entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) more]) =
      some (UInt32.ofNat row.send.una.val) := by
  have hua := una_after C hmu hlt'
  unfold earliestRtoPosition
  have hp : proj (entries inc.log) = inc.proto := rfl
  rw [TcpProtoSpec.deferredRtoOrigin_snoc_plain _ _ _ _
      (isWindowProbe_false_of_streamSend (TcpLayerTopEmitRetransFresh.stream_occupies C hmu hlt').2.2.1), ho, TcpLayerTopEmitRetransStallIdle.proj_snoc_sent,
    hp, Option.map_some, hos]
  unfold earliestOutstanding
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [hua h.1]
    rfl
  · rfl

/-- **Clause 4 of `retrans_sync` for a send from nothing outstanding.** -/
theorem fresh_r1
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    row'.retrans.r1_advised = true →
      reportsOn tcpEndpointConfig (entries (Inc.appendOwn inc
        [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log) = true →
      ∃ k t,
        sameR1Stall
          (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed
          (entries (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log)
          (UInt32.ofNat row'.send.una.val) k
          (entries (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log).length ∧
        reached
          (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed
          ((entries (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log).take k)
          (UInt32.ofNat row'.send.una.val) t
          (thresholds tcpEndpointConfig
            (Inc.appendOwn inc
              [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed
            ((entries (Inc.appendOwn inc
              [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log).take k)
            (UInt32.ofNat row'.send.una.val)).1 = true ∧
        (entries (Inc.appendOwn inc
          [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log)[k]? =
          some (.report t .excessiveRetransmission) := by
  intro hr1 hrep
  have hent : entries (Inc.appendOwn inc
      [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log =
      entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)] := by
    rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc
      [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed =
      inc.agreed := rfl
  have huna' : row'.send.una = row.send.una := C.hcore.send_una_eq
  rw [hent] at hrep
  rw [hent, hag, huna']
  obtain ⟨advReset, advKeep⟩ :=
    TcpLayerTopRowEmitRecords.sent_advised_cases _ _ _ _ s'.clock row row' s'.built C.hsent (C.hrecRow.probe_apart C.hrm0 C.hft)
  have heq : row.incarnation.send.max = row.incarnation.send.una := UScalar.eq_of_val_eq hmu
  have heq' : row.send.una = row.send.max := UScalar.eq_of_val_eq hmu.symm
  have hr1' : row'.incarnation.retrans.r1_advised = true := hr1
  cases hfh : row.retrans.first_handoff with
  | None =>
    exfalso
    have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
    have hmaxv := C.hcur.max_val
    have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
      C.ready.plan_facts.seq_le_max
    have hm : row.incarnation.send.max.val = row.incarnation.send.una.val := hmu
    have grows : row.incarnation.send.max.val < end1.val := by
      have h : row'.incarnation.send.una.val < row'.incarnation.send.max.val := hlt'
      rw [hu, hmaxv, Nat.max_def] at h
      split at h <;> omega
    have occ := C.hcur.end_ne.mp (fun e => by
      have v : end1.val = s'.built.plan.seq.val := by rw [e]
      omega)
    have farHold : row.incarnation.timers.retransmit = seq.FAR ∨
        row.incarnation.ecn.timer_hold = true := by
      by_contra hn
      rw [not_or] at hn
      have d := (C.hrecRow.deferred_origin C.hft).unheld_deferred
        (fun e => by have hf := C.hft; rw [e] at hf; exact hf)
        (fun e => by have hf := C.hft; rw [e] at hf; exact hf)
        (C.ready.occupied_not_time_wait occ) heq' hn.1 (by simpa using hn.2)
      rw [hfh] at d
      cases d
    have off := advReset ⟨hfh, farHold, heq, occ⟩
    rw [off] at hr1'
    cases hr1'
  | Deferred =>
    have keep := advKeep (.inl hlt') (Or.inr hfh)
    have hrep0 : reportsOn tcpEndpointConfig (entries inc.log) = true := by
      unfold reportsOn settingsNow at hrep ⊢
      rw [Settings.read_append, Settings.read_of_noSettings _ _ (by simp [Entry.setting])] at hrep
      exact hrep
    have switch := C.hrm0.settings_sync.2.2.2.2.2.2.1
    have hon : row.settings.reports = .On := by
      rw [hrep0] at switch
      cases h : row.settings.reports with
      | On => rfl
      | Off => rw [h] at switch; cases switch
    obtain ⟨k, t, hst, hreach, hget⟩ :=
      C.hrecRow.r1.advised C.hft (Or.inr hfh) (by rw [← keep]; exact hr1') hon
    obtain ⟨o, ho, hoseq, _, _⟩ := (C.hrecRow.handoff_sync C.hft heq').1 hfh
    have hkL := TcpLayerTopRowRecovery.sameR1Stall_lt hst
    refine ⟨k, t, ?_, by rw [List.take_append_of_le_length (Nat.le_of_lt hkL)]; exact hreach,
      by rw [List.getElem?_append_left hkL]; exact hget⟩
    refine TcpLayerTopRowRecovery.sameR1Stall_snoc_sent (fun k ss => ?_)
      (rto_position_after C hmu hlt' o ho hoseq _) k hst
    exfalso
    have out := (ss.2.1 (entries inc.log).length (Nat.le_of_lt ss.1) (Nat.le_refl _)).1
    rw [List.take_length] at out
    change outstanding (sndState inc.agreed inc.proto) _ = true at out
    rw [una_not_outstanding C hmu] at out
    cases out

end TcpLayerTopEmitRetransFreshR1
