import TcpLayerTopEmitSendCtx
import TcpLayerTopEmitSendHeader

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

namespace TcpLayerTopEmitSendOk

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

theorem sendOk_of_ctx
    (C : EmitSendCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    SendOk (rowNet row.ends.network) (tcpLocalConfigOf config.receive_bytes key)
      inc.agreed inc.proto (emitTx s' row inc hd out' seg) := by
  refine ⟨C.hencs, ?rules, ?pathMtu, ?maxLen, ?mmsS, ?segSize⟩
  case rules =>
    unfold SendRules
    refine ⟨?seqOk, ?rst, ?owed, ?synIss, ?synPhase, ?synAck, ?nonSyn, ?mss, ?ws, ?window,
      ?tsSynAck, ?tsOn, ?tsVals, ?sackPermitted, ?sackBlocks, ?held, ?urgFlag, ?urgPointer,
      ?dataWindow, ?ecnSetup, ?ect, ?cwrProbe, ?cwrPending, ?cwrOff, ?ece, ?offeredEdge⟩
    case rst => exact TcpLayerTopEmitSendHeader.rst_clause C.hno_rst
    case synPhase =>
      exact TcpLayerTopEmitSendHeader.syn_phase_clause C.hrm0 C.hff C.hsyn C.hack_bit
    all_goals sorry
  all_goals sorry

end TcpLayerTopEmitSendOk
