import TcpLayer.Lemmas.NoHangs.Measure
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt

/-! # `emit` lowers `nhWork`

A segment `prepare` answered and `emit` wrote lowers `retryBurst`
(`prepare_emit_burst_lt`, `MeetsRfc.progress`' burst), so it lowers `nhWork`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem emit_work_lt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {out out' : Slice U8}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (len : out.length = hd.len.val)
    (hemit : (tcpTakes mem).LayerInst.emit s₁ now out = ok (s', out')) :
    nhWork mem now s' < nhWork mem now s :=
  nhWork_lt_of_burst mem
    (TcpLayerTopTimersBurstHost.prepare_emit_burst_lt now hd out out' rel.toRel hprep
      nextRel len hemit)

#print axioms emit_work_lt

end TcpLayerNoHangs
