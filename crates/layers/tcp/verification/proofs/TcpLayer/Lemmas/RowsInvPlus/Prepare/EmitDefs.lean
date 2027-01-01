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
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PreparedRowPlan

/-! # TcpLayerTopRowsInvPlusPrepare: the row-emit residual structures and the four-tuple facts -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery KarnUnsampled RtoEst LastSendLe)
open TcpLayerTopRowReads (RowReads SynSentFresh CrossingTaken CrossingAwaited
  OurSynIss PeerSynIrs UnsentWnd UnsentCrossing AwaitedSyns ReopenedSettled FinAckOwed
  AwaitedFresh SynRecvMaxLe)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section RowEmitAndUnsentPlus

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- Per-step `RowEmitStepResidual` extended with the two changed-row `RowRecords` clauses
(`RowRecovery` and `RowReads`), while `RowPathCong`, `RowSackCong`, and `ReopenKept` are
discharged automatically! -/
structure RowEmitPlusStepResidual
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) : Prop
    extends TcpLayerTopTimersRowEmitInputs.RowEmitStepResidual
      mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out' seg where
  recovery_after :
    let loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
    RowRecovery row inc →
      RowRecovery row' (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)])
  reads_after :
    let loc := TcpLayerTopTimersRowEmitInputs.emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    let tx : Tx :=
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := loc
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
    let more := TcpLayerTopTimersRowEmit.rowSendMore row inc.pair
    RowReads deviceMtu row inc →
      RowReads deviceMtu row' (TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)])
  /-- The segment carries no text that the peer reported. -/
  skips : ∀ tx : Tx, tx.seg = seg → SackedSkipAtSend ((runsLaw laws).view row.sacked.rows).length inc.agreed (entries inc.log) tx

/-- Host-wide `RowEmitPlusResidual` bundle over `RowsInvPlus` / `TcpTopInvPlus`. -/
structure RowEmitPlusResidual (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop where
  step :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment},
      let nm := slotRecordId at_ row
      let net := TcpLayerTopTimersRowEmit.rowNet row.ends.network
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInvPlus mem laws config key cookieKey deviceMtu s' cs l →
      NotBeforeInv deviceMtu mem laws s' cs l →
      DueInv deviceMtu mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      TcpLayerTopTimersBurstHost.PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      TcpLayerTopTimersRowEmit.SentCorePreserved row row' →
      cs nm = init ++ [inc] →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      (∃ h, TcpLayerTopInv.TcpTopRel mem laws config key cookieKey deviceMtu s' l h) →
      TcpLayerTopTimersRowEmitResidual.PreparedRowPlan mem s' hd row →
      s'.prepared = .Row at_ →
      (∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.TimersPast s'.clock c) →
      RowEmitPlusStepResidual mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out' seg

private theorem activeOpen_of_open_not_listens_emit_local (l : List (Ev Msg))
    (hany : (entries l).any Entry.openCall = true) (hnl : listens l = false) :
    activeOpen l = true := by
  unfold activeOpen
  unfold listens at hnl
  generalize entries l = tr at hany hnl ⊢
  unfold lastCall at hnl ⊢
  induction tr using List.reverseRecOn with
  | nil => simp at hany
  | append_singleton tr e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons] at hnl ⊢
    cases e with
    | user t c =>
      cases c with
      | openActive la rb rt => rfl
      | openPassive la => simp at hnl
      | _ =>
        simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
        exact ih hany hnl
    | _ =>
      simp only [List.any_append, List.any_cons, List.any_nil, Entry.openCall, Bool.or_false] at hany
      exact ih hany hnl

theorem mem_stateOf_tcbs_eq_pair_emit_local (init : List (Inc Msg)) (d : Inc Msg)
    (aw : Option (Lookup.Awaits Address)) {p : Lookup.Pair Address}
    (hp : p ∈ (stateOf (init ++ [d]) (TcpLayerTopRecoverable.total init + d.own.length) aw).tcbs) :
    p = d.pair := by
  unfold stateOf at hp
  rw [TcpLayerTopRecoverable.current_last d init] at hp
  dsimp only at hp
  split at hp
  · simp at hp
  · split at hp
    · split at hp
      · cases aw <;> simp at hp
      · split at hp
        · simpa using hp
        · simp at hp
    · simpa using hp

theorem pair_mem_stateOf_tcbs_of_fourTuple_emit_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (init : List (Inc Msg)) (aw : Option (Lookup.Awaits Address))
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (hft : HasFourTuple row.state) :
    inc.pair ∈ (stateOf (init ++ [inc]) (TcpLayerTopRecoverable.total init + inc.own.length) aw).tcbs := by
  unfold stateOf
  rw [TcpLayerTopRecoverable.current_last inc init]
  dsimp only
  have hlog : inc.carried ++ inc.own = inc.log := rfl
  have hpr : proj (entries (inc.carried ++ inc.own)) = inc.proto := rfl
  rw [hpr, hrm.not_ended]
  by_cases hph : phase inc.agreed inc.proto = .start
  · have hst : row.state = .SynSent := by
      have h1 : rowPhase row = .start := hrm.phase_eq.symm.trans hph
      unfold rowPhase at h1
      cases hst : row.state with
      | SynSent => rfl
      | Closed => simp [HasFourTuple, hst] at hft
      | Listen => simp [HasFourTuple, hst] at hft
      | _ => rw [hst] at h1; simp at h1
    have hnl : listens inc.log = false := (hrm.live_sync hft).2 hst
    have hlive := (hrm.live_sync hft).1
    have hph' : phase inc.agreed (proj (entries inc.log)) = .start := hph
    have hany : (entries inc.log).any Entry.openCall = true := by
      unfold connectionLive at hlive
      simp only [hph', bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.and_eq_true] at hlive
      exact hlive.1
    have hao := activeOpen_of_open_not_listens_emit_local inc.log hany hnl
    rw [hlog]
    simp [hph, hnl, hao]
  · simp [hph]

end RowEmitAndUnsentPlus

end TcpLayerTopRowsInvPlusPrepare
