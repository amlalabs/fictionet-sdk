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
import TcpLayer.Lemmas.Emit.Retrans.Fresh.Probe
import TcpLayer.Lemmas.Emit.Retrans.Fresh.R1
import TcpLayer.Lemmas.Emit.Retrans.Outstanding
import TcpLayer.Lemmas.Emit.Retrans.Probe
import TcpLayer.Lemmas.Emit.Retrans.StallIdle
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Sent.ClocksNative
import TcpLayer.Lemmas.Emit.Sent.StallNative
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.RowBoundsOfRowsInv
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.KarnOnce.OutstandingWitness
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: `RowMatchesInc.retrans_sync` for the row after the segment goes out

`retrans_sync_of_ctx` is the `retrans_sync` field of `RowMatchesInc` for the row after a row
emit, proved from the facts in hand when the segment goes out (`EmitSendCtx`). The field has
four clauses, read while data is outstanding after the send (SND.UNA < SND.MAX):

1. the stall clock: `stalledSince` at SND.UNA is `retrans.una_since`;
2. with the idle state on, `outstanding_since = retrans.una_since`;
3. with a zero send window, `rtoProbeSince` at SND.UNA is `retrans.probe_since`;
4. with `retrans.r1_advised` set and reports on, the R1 report is in the stall (`sameR1Stall`).

The proof splits on the row before the send.

* `running`: data was outstanding before the send (SND.UNA < SND.MAX). All four clauses come
  from `TcpLayerTopTimersRowEmitActive.retrans_sync_after_emit`; its premises about a fresh
  stall are vacuous here. What `Conn::sent` does to the clocks is one lemma each.
* `fresh`: nothing was outstanding before the send (SND.MAX = SND.UNA) and the send put data
  outstanding. One lemma per clause. `retrans_sync_after_emit` does not cover this case: its
  premise `hr1_fresh_false` (nothing outstanding gives `r1_advised = false`) fails for a first
  segment the layer below deferred, whose retransmission timer reached R1 before the wire send
  (`Conn::retransmit_timeout` sets `r1_advised`; `Conn::sent` keeps it under
  `FirstHandoff::Deferred`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Fld Inc.appendOwn appendOwn_entries)
open TcpLayerTopTimersRowEmit (rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitAuxNil)
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitRetransSync

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-! ## Facts both cases use -/

/-- The emitted transmission is stamped with the row's clock. -/
theorem emit_time
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).t = row.now.val := by
  show s'.clock.val = row.now.val
  rw [C.hnow]

/-- With data outstanding the row's SYN has gone: ISS < SND.MAX. -/
theorem iss_lt_max
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    row.send.una.val < row.send.max.val → row.send.iss.val < row.send.max.val := by
  intro h
  have h1 := C.ready.iss_una
  omega

/-! ## Data outstanding before the send -/

/-- `Conn::sent` keeps the wire clock `retrans.una_since` when data was outstanding before the
send: it writes `una_since` only under `prev_max == SND.UNA` (`output.rs`, the `rearm` branch).
Donor: `TcpLayerTopRowEmitRecords.sent_stall_cases` walks the same branch for `retry_since`
(`tup_stall_cases`, `after_tuple_stall` carry `una_since` through the tail). -/
theorem una_since_kept
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hlt0 : row.send.una.val < row.send.max.val) :
    row'.retrans.una_since = row.retrans.una_since := by
  have hne : row.incarnation.send.max ≠ row.incarnation.send.una := by
    intro e
    have h : row.incarnation.send.una.val < row.incarnation.send.max.val := hlt0
    rw [e] at h
    exact Nat.lt_irrefl _ h
  exact (TcpLayerTopEmitSentClocksNative.sent_wire_cases _ _ _ _ s'.clock row row' s'.built
    C.ready.plan_facts.seq_le_max C.hsent).1 hne

/-- `Conn::sent` keeps `outstanding_since` when data was outstanding before the send:
`idle_sent` writes it only under `SND.MAX == SND.UNA` (`alive.rs`). Donor: `SentPost.idle_on`
gives "kept or `now`"; the `hos` pair in `TcpLayerTopTimersBurstSentCursorSteps` has the exact
split on SND.UNA < SND.MAX. -/
theorem outstanding_since_kept
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hlt0 : row.send.una.val < row.send.max.val) :
    row.idle = conn.Idle.On → row'.outstanding_since = row.outstanding_since := by
  intro hon
  have hne : row.incarnation.send.max ≠ row.incarnation.send.una := by
    intro e
    have h : row.incarnation.send.una.val < row.incarnation.send.max.val := hlt0
    rw [e] at h
    exact Nat.lt_irrefl _ h
  exact (TcpLayerTopEmitSentClocksNative.sent_outstanding_cases _ _ _ _ s'.clock row row' s'.built
    C.ready.rto_ge C.hsent hon).2 (fun h => hne h.2)

/-- `Conn::sent` on the zero-window probe clock against the specification's probe count, with a
zero send window: a non-SYN stream segment covering SND.UNA in the zero-window regime starts the
clock at `now` when it was off (`sent_zwp`), and nothing else moves it. The native clock is
`TcpLayerTopEmitRetransProbe.probe_since_sent`, its start test is the specification's by
`probe_cond_iff`, and `now` is not `FAR` because the host clock is below it
(`EmitSendCtx.hclock_far`). -/
theorem probe_since_step
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (_hlt0 : row.send.una.val < row.send.max.val) (hw0 : row.send.window = 0#u64) :
    ((zeroWindowRegime inc.agreed inc.proto && !(emitTx s' row inc hd out' seg).seg.header.flags.syn &&
        streamSend inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg &&
        occupies (emitTx s' row inc hd out' seg).seg (UInt32.ofNat row.send.una.val)) = true →
      (row.retrans.probe_since = seq.FAR → row'.retrans.probe_since = row.now ∧ row.now ≠ seq.FAR) ∧
      (row.retrans.probe_since ≠ seq.FAR → row'.retrans.probe_since = row.retrans.probe_since)) ∧
    ((zeroWindowRegime inc.agreed inc.proto && !(emitTx s' row inc hd out' seg).seg.header.flags.syn &&
        streamSend inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg &&
        occupies (emitTx s' row inc hd out' seg).seg (UInt32.ofNat row.send.una.val)) = false →
      row'.retrans.probe_since = row.retrans.probe_since) := by
  have hs := TcpLayerTopEmitRetransProbe.probe_since_sent C
  have hiff := TcpLayerTopEmitRetransProbe.probe_cond_iff C hw0
  have hnow : row.now ≠ seq.FAR := fun e => by
    have h := C.hclock_far
    rw [← C.hnow, e] at h
    exact Nat.lt_irrefl _ h
  refine ⟨fun hc => ⟨fun hf => ⟨?_, hnow⟩, fun hf => ?_⟩, fun hc => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hiff.mp hc
    rw [hs, ite_eq_left ⟨hw0, h1, h2, h3, h4, hf⟩]
  · rw [hs]
    exact ite_eq_right fun h => hf h.2.2.2.2.2
  · rw [hs]
    refine ite_eq_right fun h => ?_
    have e := hiff.mpr ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
    rw [hc] at e
    exact Bool.false_ne_true e

/-- SND.UNA is still outstanding in the specification's send state after the send. Donor:
`RowMatchesInc.snd_sync` (SND.UNA, SND.NXT of the log before), `sndState_snoc_sent` and
`TcpLayerTopTimersRowEmitActive.sndState_una_snoc_sent_of_not_first_syn`. -/
theorem outstanding_after
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hlt0 : row.send.una.val < row.send.max.val) :
    outstanding (sndState inc.agreed (inc.proto ++ [.sent (emitTx s' row inc hd out' seg)]))
      (UInt32.ofNat row.send.una.val) = true := by
  obtain ⟨_, _, hroom⟩ := TcpLayerTopFrame.rowBounds_of_rowsInv C.hRows C.hslot C.hft
  obtain ⟨hiss, huna, hnxt, _⟩ := C.hrm0.snd_sync C.hft (iss_lt_max C hlt0)
  exact TcpLayerTopEmitRetransOutstanding.outstanding_snoc_sent_una inc.agreed inc.proto _
    row.send.una.val row.send.max.val (by rw [hiss]; rfl) huna hnxt hlt0 hroom

/-- **`retrans_sync` after the emit, data outstanding before it.** `Conn::sent` keeps the R1
mark here (`sent_advised_cases`). -/
theorem running
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (l' : List (CallsEv Msg)) (hlt0 : row.send.una.val < row.send.max.val) :
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))])
      .retrans_sync := by
  dsimp only [Fld.holds]
  have hne : row.incarnation.send.max ≠ row.incarnation.send.una := by
    intro e
    have h : row.incarnation.send.una.val < row.incarnation.send.max.val := hlt0
    rw [e] at h
    exact Nat.lt_irrefl _ h
  exact TcpLayerTopTimersRowEmitActive.retrans_sync_after_emit
    (tx := emitTx s' row inc hd out' seg) (more := rowSendMore row inc.pair)
    C.hft C.hrm0 C.hcore (emit_time C)
    (fun _ => ⟨una_since_kept C hlt0, outstanding_since_kept C hlt0⟩)
    (fun hmu _ => absurd hmu (by omega))
    (fun _ hw0 => ⟨(probe_since_step C hlt0 hw0).1, (probe_since_step C hlt0 hw0).2,
      fun hmu => absurd hmu (by omega)⟩)
    ((TcpLayerTopRowEmitRecords.sent_advised_cases _ _ _ _ s'.clock row row' s'.built C.hsent).2
      (Or.inl hne))
    (fun hmu => absurd hmu (by omega))
    C.ready.una_max
    (iss_lt_max C)
    (fun _ => outstanding_after C hlt0)

/-! ## Nothing outstanding before the send -/

/-- A send that puts data outstanding from nothing outstanding starts the wire clock at `now`:
`Conn::sent` sets `una_since = now` under `prev_max == SND.UNA && end > prev_max`, with or
without a deferred first handoff. Donor: `TcpLayerTopRowEmitRecords.sent_stall_cases` proves
this for `FirstHandoff::None` with the timer stopped or held; the deferred case walks the same
branch (`tup_stall_cases`). -/
theorem sent_una_since_fresh
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    row'.retrans.una_since = row.now := by
  have heq : row.incarnation.send.max = row.incarnation.send.una := UScalar.eq_of_val_eq hmu
  have grows : row.incarnation.send.una.val < row'.incarnation.send.max.val := by
    have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcore.send_una_eq
    have h : row'.incarnation.send.una.val < row'.incarnation.send.max.val := hlt'
    rw [hu] at h
    exact h
  rw [C.hnow]
  exact (TcpLayerTopEmitSentClocksNative.sent_wire_cases _ _ _ _ s'.clock row row' s'.built
    C.ready.plan_facts.seq_le_max C.hsent).2 heq grows

/-- The same send starts `outstanding_since` at `now` when the idle state is on: `idle_sent`
writes it for an occupying segment under `SND.MAX == SND.UNA`. Donor: the `hos` pair in
`TcpLayerTopTimersBurstSentCursorSteps`. -/
theorem sent_outstanding_since_fresh
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    row.idle = conn.Idle.On → row'.outstanding_since = row.now := by
  intro hon
  have heq : row.incarnation.send.max = row.incarnation.send.una := UScalar.eq_of_val_eq hmu
  have grows : row.incarnation.send.una.val < row'.incarnation.send.max.val := by
    have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcore.send_una_eq
    have h : row'.incarnation.send.una.val < row'.incarnation.send.max.val := hlt'
    rw [hu] at h
    exact h
  have hmax := C.hcur.max_val
  have hseq := C.ready.plan_facts.seq_le_max
  have hne : end1 ≠ s'.built.plan.seq := by
    intro e
    have hv : end1.val = s'.built.plan.seq.val := by rw [e]
    have hm : row.incarnation.send.max.val = row.incarnation.send.una.val := hmu
    rw [Nat.max_def] at hmax
    split at hmax <;> omega
  rw [C.hnow]
  exact (TcpLayerTopEmitSentClocksNative.sent_outstanding_cases _ _ _ _ s'.clock row row' s'.built
    C.ready.rto_ge C.hsent hon).1 ⟨C.hcur.end_ne.mp hne, heq⟩

/-- The segment that puts data outstanding from nothing outstanding is a stream send that
occupies SND.UNA. Donor: the third bullet of the `retrans_timer_ge_lastSend` case of
`TcpLayerTopTimersRowEmitResidual.rowMatchesInc_after_emit_of_minimal` proves exactly this
(`hfresh_occ`) from `sent_retransmit_timer`, `HeldBelow` and `snd_sync`. -/
theorem fresh_stream_occupies
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    streamSend inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg = true ∧
      occupies (emitTx s' row inc hd out' seg).seg (UInt32.ofNat row.send.una.val) = true := by
  obtain ⟨_, _, hss, hocc⟩ := TcpLayerTopEmitRetransFresh.stream_occupies C hmu hlt'
  exact ⟨hss, hocc⟩

/-- With nothing outstanding the specification's stall clock at SND.UNA is off: no stream send
occupies SND.UNA yet (`RowMatchesInc.snd_sync`: SND.NXT of the log is SND.MAX), and the ACK that
emptied the flight cleared it. -/
theorem stalled_none_of_idle
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) :
    stalledSince inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val) = none := by
  obtain ⟨net0, -, -, het0⟩ :=
    (C.hR.1 (slotRecordId at_ row) C.hrm0.in_names).2.2.2.2.2.2.2.2 inc (by rw [C.hcs_nm]; simp)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hevok⟩ := het0.2.2.2.2.1
  have hiu := C.ready.iss_una
  by_cases hlt : row.send.iss.val < row.send.una.val
  · obtain ⟨_, huna, hnxt, _⟩ := C.hrm0.snd_sync C.hft (by omega)
    by_contra hne
    rcases TcpLayerTopEmitRetransStallIdle.stall_outstanding inc.agreed net0 _ _ (entries inc.log)
      hevok hne with ho | hu
    · change outstanding (sndState inc.agreed inc.proto) _ = true at ho
      rw [TcpLayerTopRowRecoveryKarnOnce.outstanding_iff, huna, hnxt, hmu] at ho
      simp at ho
    · exact hu huna
  · have heq : row.send.max.val = row.send.iss.val := by omega
    have hsyns := (C.hrm0.unsent_syn_no_syns C.hft heq).1
    exact TcpLayerTopEmitRetransStallIdle.stall_none_of_iss_none inc.agreed net0 _ _
      (entries inc.log) hevok (TcpProtoSpec.SendStream.iss_none_of_ourSyns_nil _ hsyns)

/-- **Clause 1, fresh stall**: the stall clock starts at this send. -/
theorem fresh_stalled
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    stalledSince
        (Inc.appendOwn inc [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed
        (entries (Inc.appendOwn inc
          [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log)
        (UInt32.ofNat row'.send.una.val) =
      some row'.retrans.una_since.val := by
  have hent : entries (Inc.appendOwn inc
      [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log =
      entries inc.log ++ [.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair)] := by
    rw [appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc
      [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed =
      inc.agreed := rfl
  have huna : row'.send.una = row.send.una := C.hcore.send_una_eq
  obtain ⟨hss, hocc⟩ := fresh_stream_occupies C hmu hlt'
  have hnone := stalled_none_of_idle C hmu
  have hus := sent_una_since_fresh C hmu hlt'
  have ht := emit_time C
  rw [hent, hag, huna, TcpLayerTopTimersRowEmitActive.stalledSince_snoc_sent,
    show proj (entries inc.log) = inc.proto from rfl]
  simp only [hss, hocc, Bool.and_true, ↓reduceIte, hnone, Option.none_or, hus, ht]

/-- **Clause 2, fresh stall**: with the idle state on both clocks start at this send. -/
theorem fresh_idle
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    row'.idle = conn.Idle.On → row'.outstanding_since = row'.retrans.una_since := by
  intro hid
  have hidle : row'.idle = row.idle := C.hcore.idle_eq
  rw [sent_outstanding_since_fresh C hmu hlt' (hidle.symm.trans hid),
    sent_una_since_fresh C hmu hlt']

/-- **Clause 3, fresh stall**: the zero-window probe clock. With nothing outstanding and no
deferred first segment the probe clock is off before the send (the ACK that emptied the flight
cleared it) and this send starts it when it is a probe; a first segment the layer below deferred
carries the clock `arm_deferred_first` started (`deferredRtoOrigin`). The off clock is
`RowRecovery`'s deferred-origin clause `idle_probe_far`
(`TcpLayerTopEmitRetransFreshProbe.fresh_probe_of_idle_far`). -/
theorem fresh_probe
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) :
    row'.send.window = 0#u64 →
      rtoProbeSince
          (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).agreed
          (entries (Inc.appendOwn inc
            [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))]).log)
          (UInt32.ofNat row'.send.una.val) =
        (if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val) :=
  TcpLayerTopEmitRetransFreshProbe.fresh_probe_of_idle_far C hmu
    ((C.hrecRow.deferred_origin C.hft).idle_probe_far C.hft)

/-- **Clause 4, fresh stall**: the R1 mark. With no deferred first handoff `Conn::sent` clears
the mark (`sent_advised_cases`, first half: the timer is stopped or held with nothing
outstanding), so the clause is vacuous. Under `FirstHandoff::Deferred` the mark is kept
(`sent_advised_cases`, second half) and the report is in the held segment's stall:
`TcpLayerTopRowRecovery.R1Advised` of `C.hrecRow`, carried across the send by
`TcpLayerTopRowRecovery.sameR1Stall_snoc_sent`. -/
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
  exact TcpLayerTopEmitRetransFreshR1.fresh_r1 C hmu hlt'

/-- **`retrans_sync` after the emit, nothing outstanding before it.** -/
theorem fresh
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (l' : List (CallsEv Msg)) (hmu : row.send.max.val = row.send.una.val) :
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))])
      .retrans_sync := by
  dsimp only [Fld.holds]
  intro _ hlt'
  exact ⟨fresh_stalled C hmu hlt', fresh_idle C hmu hlt', fresh_probe C hmu,
    fresh_r1 C hmu hlt'⟩

/-! ## The field -/

/-- **`RowMatchesInc.retrans_sync` for the row after a row emit**, as the assembly states it. -/
theorem retrans_sync_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    Fld.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val
        (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair) emitAuxNil)
      (slotRecordId at_ row) row'
      (Inc.appendOwn inc [.entry (.sent (emitTx s' row inc hd out' seg) (rowSendMore row inc.pair))])
      .retrans_sync := by
  by_cases hlt0 : row.send.una.val < row.send.max.val
  · exact running C _ hlt0
  · have hle := C.ready.una_max
    exact fresh C _ (by omega)

end TcpLayerTopEmitRetransSync
