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
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PreparedRowPlan

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual
  rowMatchesInc_after_emit)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow sent_post_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # TcpLayerTopRowEmitRecordsCtx: the context of one row emit, for the changed row's records

`EmitRecCtx` bundles every fact the row-emit step has about one `Layer.emit` of a prepared row
(`output.Conn.write` then `output.Conn.sent`, the segment `tx` appended to the row's log as
`.sent tx more`): the step's hypotheses, the `sent` cursor and post-state (`sent_post_spec`), the
plan facts of `prepare`, and the minimal residual's step results (`RowEmitStepResidual`, and the
row's `RowMatchesInc` after the emit). `emitRecCtx_of` builds it. The records lemmas
(`RowRecovery`, `RowReads` after the emit) read it. -/

variable {M Bf Rn Rw Ow : Type}

/-- Every fact of one row emit that the changed row's records read. `tx` and `more` are the
appended send (`htx`, `hmore`); `end1` is the end of the segment's sequence space. -/
structure EmitRecCtx
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out out' : Slice U8) (seg : TcpProtoSpec.Segment) (tx : Tx) (more : SendMore)
    (end1 : U64) : Prop where
  htx : tx =
    { t := s'.clock.val
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
  hmore : more = rowSendMore row inc.pair
  hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey)
  hRowsP : RowsInvPlus mem laws config key cookieKey deviceMtu s' cs l
  hNB : NotBeforeInv deviceMtu mem laws s' cs l
  hDue : DueInv deviceMtu mem laws s' cs l
  hslot : SlotSome mem s' at_ row
  hslot'' : SlotSome mem s'' at_ row'
  hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows
  hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j
  hclk : s''.clock = s'.clock
  ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len
  hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan
  hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan
  hnow : row.now = s'.clock
  hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out')
  hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row'
  hcore : SentCorePreserved row row'
  hcs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val)
  hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val
  hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val
  hdlen : seg.data.length = s'.built.plan.text.val
  hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1
  hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0
  hrel : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key cookieKey deviceMtu s' l h
  hprepare : TcpLayerTopTimersRowEmitResidual.PreparedRowPlan mem s' hd row
  hselected : s'.prepared = .Row at_
  /-- The row has its four-tuple (`PreparedRowReady.live`). -/
  hfour : HasFourTuple row.state
  /-- The `sent` cursor and post-state (`sent_post_spec`). -/
  hcur : SentCursor row s'.built.plan row' end1
  hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1
  /-- The plan facts of `prepare` (`prepare_row_plan_facts`). -/
  hplan : PlanFlagFacts row s'.built.plan ∧
    HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan
  /-- The minimal residual's step results. -/
  hbase : RowEmitStepResidual mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out' seg
  /-- The row matches its log after the emit. -/
  hrm' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws)
    (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
    (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)])

end TcpLayerTopRowEmitRecords
