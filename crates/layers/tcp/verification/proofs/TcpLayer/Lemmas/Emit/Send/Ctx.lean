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
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Row.Emit.TextRing
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PreparedRowPlan

/-! # Row emit: the facts in hand when the segment goes out

`EmitSendCtx` holds exactly the hypotheses of
`TcpLayerTopTimersRowEmitResidual.rowEmitStepResidual_of_minimal` that exist before the segment is
sent. Every clause of `SendOk` for the emitted segment is proved from one `C : EmitSendCtx ...`, so a
clause lemma can use any fact the assembly has and no fact it does not have. The assembly builds `C`
from its own hypotheses and gets `SendOk` from `TcpLayerTopEmitSendOk.sendOk_of_ctx`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal)
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts HeldBelow SentPost prepare_row_plan_facts)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendCtx

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The facts in hand when a row's segment goes out: the hypotheses of
`rowEmitStepResidual_of_minimal`, without the residual step itself. -/
structure EmitSendCtx
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out out' : Slice U8) (seg : TcpProtoSpec.Segment) (end1 : U64) : Prop where
  hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey)
  hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l
  hNB : NotBeforeInv deviceMtu mem laws s' cs l
  hDue : DueInv deviceMtu mem laws s' cs l
  hslot : SlotSome mem s' at_ row
  hslot'' : SlotSome mem s'' at_ row'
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
  hcur : SentCursor row s'.built.plan row' end1
  hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1
  hcs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val)
  hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val
  hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val
  hdlen : seg.data.length = s'.built.plan.text.val
  hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1
  hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0
  hrelE : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key cookieKey deviceMtu s' l h
  hprep : TcpLayerTopTimersRowEmitResidual.PreparedRowPlan mem s' hd row
  hsel : s'.prepared = .Row at_
  hreads : RowReads deviceMtu row inc
  hrecRow : RowRecovery row inc
  hsackRow : RowSackCong (runsLaw laws) row inc
  htw_live : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.TimersPast s'.clock c
  /-- The row's path facts (`RowsInvPlus.path`): the learned path MSS against the log's path
  limit, and SMSS against the learned path. -/
  hpathRow : TcpLayerTopRowPath.RowPathCong deviceMtu row inc
  /-- The host clock is below `FAR` (`ClockInv.clock_lt_far`). -/
  hclock_far : s'.clock.val < seq.FAR.val

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- The transmission the row emits, exactly as the assembly states it. -/
def emitTx (s' : Tcp M Bf Rn Rw Ow) (row : conn.Conn Bf Rn) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (out' : Slice U8) (seg : TcpProtoSpec.Segment) : Tx :=
  { t := s'.clock.val, seg := seg, bytes := tcpOcts out'.val,
    ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1)),
    dontFragment := true
    loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
    isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }

namespace EmitSendCtx

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
include C

theorem hft : HasFourTuple row.state := C.ready.live

theorem ring : 0 < s'.built.plan.text.val → RingWf (bufLaw laws) row.send_buffer :=
  TcpLayerTopTimersRowEmit.ring_of_text C.hR C.hRows C.hNB C.hslot C.hspan

theorem hplan : PlanFlagFacts row s'.built.plan ∧
    HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan := by
  exact ⟨C.hprep.flags, C.hprep.held⟩

theorem hff : PlanFlagFacts row s'.built.plan := C.hplan.1

/-- The segment's ports, RST and ACK bits as `write` put them on the wire. -/
theorem wire_bits :
    seg.header.srcPort = inc.pair.localSocket.port ∧ seg.header.dstPort = inc.pair.remoteSocket.port ∧
      seg.header.flags.rst = s'.built.plan.flags.val.testBit 2 ∧
      seg.header.flags.ack = s'.built.plan.flags.val.testBit 4 := by
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  exact TcpLayerTopTimersRowEmitInputs.emit_ports_from_pair mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len out out' seg inc.pair
    C.ready C.hspan hbuf (C.hrm0.pair_eq C.hft) C.hwr C.hencs

theorem hno_rst : seg.header.flags.rst = false := C.wire_bits.2.2.1.trans C.hff.no_rst

theorem hack_bit : seg.header.flags.ack = s'.built.plan.flags.val.testBit 4 := C.wire_bits.2.2.2

end EmitSendCtx

end TcpLayerTopEmitSendCtx
