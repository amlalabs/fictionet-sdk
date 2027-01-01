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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.H.DataWindowFill
import TcpLayer.Lemmas.Emit.Send.H.NonSynFill
import TcpLayer.Lemmas.Emit.Send.H.OfferedEdgeFill
import TcpLayer.Lemmas.Emit.Send.H.OptionsEcnFill.EcnSetupOfCtx
import TcpLayer.Lemmas.Emit.Send.H.OptionsEcnFill.WsOfCtx
import TcpLayer.Lemmas.Emit.Send.H.OwedReply
import TcpLayer.Lemmas.Emit.Send.H.SackFill
import TcpLayer.Lemmas.Emit.Send.H.SeqOk
import TcpLayer.Lemmas.Emit.Send.H.SizesFill
import TcpLayer.Lemmas.Emit.Send.H.SynAckFill
import TcpLayer.Lemmas.Emit.Send.H.SynIssFill
import TcpLayer.Lemmas.Emit.Send.H.TsFill.TsSynAckOfCtx
import TcpLayer.Lemmas.Emit.Send.H.TsFill.TsValsOfCtx
import TcpLayer.Lemmas.Emit.Send.H.WindowFill
import TcpLayer.Lemmas.Emit.Send.Header
import TcpLayer.Lemmas.Emit.Send.Urg.Clause
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: `SendOk` for the segment a row emits

`sendOk_of_ctx` is `TcpProtoSpec.SendOk` for the emitted transmission, laid out clause by clause
in the order of `SendOk` and `SendRules`. Each clause is proved from the facts in hand when the
segment goes out (`EmitSendCtx`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendOk

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

theorem sendOk_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    SendOk (rowNet row.ends.network) (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key)
      inc.agreed inc.proto (emitTx s' row inc hd out' seg) := by
  refine ⟨C.hencs, ?rules, ?pathMtu, ?maxLen, ?mmsS, ?segSize⟩
  case rules =>
    unfold SendRules
    refine ⟨?seqOk, ?rst, ?owed, ?synIss, ?synPhase, ?synAck, ?nonSyn, ?mss, ?ws, ?window,
      ?tsSynAck, ?tsOn, ?tsVals, ?sackPermitted, ?sackBlocks, ?held, ?urgFlag, ?urgPointer,
      ?dataWindow, ?ecnSetup, ?ect, ?cwrProbe, ?cwrPending, ?cwrOff, ?ece, ?offeredEdge⟩
    case seqOk => exact TcpLayerTopEmitSendHSeqOk.seqOk_of_ctx C
    case rst => exact TcpLayerTopEmitSendHeader.rst_clause C.hno_rst
    case owed => exact TcpLayerTopEmitSendHOwedReply.owed_of_ctx C
    case synIss => exact TcpLayerTopEmitSendHSynIssFill.synIss_of_ctx C
    case synPhase =>
      exact TcpLayerTopEmitSendHeader.syn_phase_clause C.hrm0 C.hff C.hsyn C.hack_bit
    case synAck => exact TcpLayerTopEmitSendHSynAckFill.synAck_of_ctx C
    case nonSyn => exact TcpLayerTopEmitSendHNonSynFill.nonSyn_of_ctx C
    case mss => exact TcpLayerTopEmitSendHOptionsEcnFill.mss_of_ctx C
    case ws => exact TcpLayerTopEmitSendHOptionsEcnFill.ws_of_ctx C
    case window => exact TcpLayerTopEmitSendHWindowFill.window_of_ctx C
    case tsSynAck => exact TcpLayerTopEmitSendHTsFill.tsSynAck_of_ctx C
    case tsOn => exact TcpLayerTopEmitSendHTsFill.tsOn_of_ctx C
    case tsVals => exact TcpLayerTopEmitSendHTsFill.tsVals_of_ctx C
    case sackPermitted => exact TcpLayerTopEmitSendHOptionsEcnFill.sackPermitted_of_ctx C
    case sackBlocks => exact TcpLayerTopEmitSendHSackFill.sackBlocks_of_ctx C
    case held => exact TcpLayerTopEmitSendHSackFill.held_of_ctx C
    case urgFlag => exact TcpLayerTopEmitSendUrgClause.urgFlag_of_ctx C
    case urgPointer => exact TcpLayerTopEmitSendUrgClause.urgPointer_of_ctx C
    case dataWindow => exact TcpLayerTopEmitSendHDataWindowFill.dataWindow_of_ctx C
    case ecnSetup => exact TcpLayerTopEmitSendHOptionsEcnFill.ecnSetup_of_ctx C
    case ect => exact TcpLayerTopEmitSendHOptionsEcnFill.ect_of_ctx C
    case cwrProbe => exact TcpLayerTopEmitSendHOptionsEcnFill.cwrProbe_of_ctx C
    case cwrPending => exact TcpLayerTopEmitSendHOptionsEcnFill.cwrPending_of_ctx C
    case cwrOff => exact TcpLayerTopEmitSendHOptionsEcnFill.cwrOff_of_ctx C
    case ece => exact TcpLayerTopEmitSendHOptionsEcnFill.ece_of_ctx C
    case offeredEdge => exact TcpLayerTopEmitSendHOfferedEdgeFill.offeredEdge_of_ctx C
  case pathMtu => exact TcpLayerTopEmitSendHSizesFill.pathMtu_of_ctx C
  case maxLen => exact TcpLayerTopEmitSendHSizesFill.maxLen_of_ctx C
  case mmsS => exact TcpLayerTopEmitSendHSizesFill.mmsS_of_ctx C
  case segSize => exact TcpLayerTopEmitSendHSizesFill.segSize_of_ctx C

end TcpLayerTopEmitSendOk
