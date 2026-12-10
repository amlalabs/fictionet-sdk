import TcpProtoSpec.SendStream
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Send.CallSendRecords
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataRelOnTime
open TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataSend

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- **Phase 2 `call_send`.** -/
theorem call_send
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey s l h)
    [noCookie : NoCookieKey cookieKey] :
    CallObl mem laws config key cookieKey s l h now (.SendWritten nm count urgent, data) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (call_send_records now nm count urgent data hrel hreads hrows hnb hdue).toCallObl

#print axioms call_send
end TcpLayerTopDataSend
