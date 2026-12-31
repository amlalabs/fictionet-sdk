import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Call.Records.CallClose
import TcpLayer.Lemmas.Close.Call.Records.CallCloseRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame TcpLayerTopCloseStale
open TcpLayerTopCloseUserRfc TcpLayerTopCloseUserRfc2 TcpLayerTopCloseReopen
open TcpLayerTopCloseHelpers
open TcpLayerTopHandshakeReclaim
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **`call_close`, carried** over `TcpTopInvPlus`. -/
theorem call_close_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopRowsInvPlus.CallSteps mem laws config key cookieKey deviceMtu s l h now (.Close nm, data)
      (TcpLayerTopRowsInvPlus.closeSteps mem s nm data) :=
  TcpLayerTopRowsInvPlus.callSteps_of_records H (fun _ reads rows notBefore due =>
    call_close_records now nm data H.toRel reads rows notBefore due)

/-- `call_release_records`, carried over `TcpTopInvPlus`. -/
theorem call_release_plus
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopRowsInvPlus.CallSteps mem laws config key cookieKey deviceMtu s l h now (.Release nm, data)
      (TcpLayerTopRowsInvPlus.releaseSteps mem s nm data) :=
  TcpLayerTopRowsInvPlus.callSteps_of_records H (fun _ reads rows notBefore due =>
    call_release_records now nm data H.toRel reads rows notBefore due)

end main

end TcpLayerTopCloseCall

#print axioms TcpLayerTopCloseCall.call_close_plus
