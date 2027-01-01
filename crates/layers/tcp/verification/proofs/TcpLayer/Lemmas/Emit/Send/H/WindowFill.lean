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
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the window clause of `SendRules` for the emitted segment

`window_of_ctx` is the `window` case of `TcpLayerTopEmitSendOk.sendOk_of_ctx`. The emitted
transmission's `loc` is `emitSendLocal` of its own segment, which records the window field exactly
as the wire carries it (`emitSendLocal_window_syn`, `emitSendLocal_window_nonSyn`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHWindowFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

theorem window_of_ctx
    (_C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    if (emitTx s' row inc hd out' seg).seg.header.flags.syn = true then
      (emitTx s' row inc hd out' seg).seg.header.window.toNat =
        min (emitTx s' row inc hd out' seg).loc.rcvWnd 65535
    else
      (emitTx s' row inc hd out' seg).seg.header.window.toNat =
          (emitTx s' row inc hd out' seg).loc.rcvWnd / 2 ^ rcvShiftNow inc.agreed inc.proto ∧
        (emitTx s' row inc hd out' seg).loc.rcvWnd / 2 ^ rcvShiftNow inc.agreed inc.proto <
          65536 := by
  show if seg.header.flags.syn = true then _ else _
  by_cases hs : seg.header.flags.syn = true
  · simp only [hs, ↓reduceIte]
    exact (TcpLayerTopTimersRowEmitInputs.emitSendLocal_window_syn inc.agreed inc.proto row
      s'.built.plan.seq seg hs).symm
  · have hf : seg.header.flags.syn = false := by simpa using hs
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨h1, h2⟩ := TcpLayerTopTimersRowEmitInputs.emitSendLocal_window_nonSyn inc.agreed
      inc.proto row s'.built.plan.seq seg hf
    exact ⟨h1.symm, h2⟩

end TcpLayerTopEmitSendHWindowFill
