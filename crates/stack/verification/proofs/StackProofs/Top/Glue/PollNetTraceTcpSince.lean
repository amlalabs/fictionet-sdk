import StackProofs.Top.Glue.PollNetTraceTcpLeftOnly
import TcpLayer.Top.Calls.ListenersStood
import TcpLayer.Top.Wake.TextStood

/-! # TCP's relation since a step began

`TcpSinceRel` is TCP's relation where a step began at the host `start` and the log `began`: text that waited all along
still counts its wait from where it did there (`TcpTop.TextStood`), and the numbers of the connections of listeners stand
(`TcpTop.ListenersStand`). Every call of the layer keeps it. -/

open Aeneas Aeneas.Std Result fictionet_core
open Machines Machines.Calls
open TcpLayerTopJoin (TcpSettleEv LayerEvSettle)
open TcpProtoSpec.HostCalls (TcpHostConfig tcpBack tcpArrivalEvidence)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM B G C O : Type} {mem : fictionet_layer_tcp.memory.Memory TM B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {start : fictionet_layer_tcp.Tcp TM B G C O} {began : List TcpSettleEv}

/-- TCP's relation, and what stands since the host was `start` at the log `began`. -/
def TcpSinceRel (mem : fictionet_layer_tcp.memory.Memory TM B G C O) (laws : TcpLayerTopInv.TcpStorageLaws mem)
    (config : TcpHostConfig) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey)
    (deviceMtu : U32) (start : fictionet_layer_tcp.Tcp TM B G C O) (began : List TcpSettleEv)
    (host : fictionet_layer_tcp.Tcp TM B G C O) (log : List TcpSettleEv) (events : List LayerEvSettle) : Prop :=
  TcpLeftRel mem laws config key cookieKey deviceMtu host log events ∧
    TcpTop.TextStood mem laws config key cookieKey deviceMtu start began host log ∧
    TcpTop.ListenersStand mem config key cookieKey deviceMtu start began host log events

theorem TcpSinceRel.trans {mid host : fictionet_layer_tcp.Tcp TM B G C O} {es es' : List TcpSettleEv} {h h' : List LayerEvSettle}
    (first : TcpSinceRel mem laws config key cookieKey deviceMtu start began mid (began ++ es) h)
    (next : TcpSinceRel mem laws config key cookieKey deviceMtu mid (began ++ es) host (began ++ es ++ es') h') :
    TcpSinceRel mem laws config key cookieKey deviceMtu start began host (began ++ es ++ es') h' :=
  ⟨next.1, first.2.1.trans first.1.1 next.2.1, first.2.2.trans next.2.2⟩

theorem tcp_since_meets_rfc {memoryOf} :
    MeetsRfc (TcpLayerTopInv.tcpTakes mem) (TcpLayerTopJoin.tcpHostApiWithSettleOn mem memoryOf deviceMtu)
      (TcpTop.tcpForm config key cookieKey deviceMtu) TcpLayerTopJoin.tcpReadingWithSettle
      TcpProtoSpec.maxIpPayload tcpBack (fun _ _ => True)
      (TcpSinceRel mem laws config key cookieKey deviceMtu start began)
      (arrivalEvidence := some (tcpArrivalEvidence deviceMtu)) := by
  unfold TcpSinceRel
  simpa only [and_assoc] using (tcp_left_meets_rfc.restrict_log (TcpTop.text_stood_keeps fun rel => rel.1)).restrict_log
    (TcpTop.listeners_stand_keeps fun rel => rel.1.1)

#print axioms tcp_since_meets_rfc

end StackGlue.Poll
