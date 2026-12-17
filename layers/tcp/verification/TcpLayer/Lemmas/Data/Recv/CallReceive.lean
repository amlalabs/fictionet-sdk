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
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Data.Recv.CallReceiveRecords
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

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRecv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `call_receive_records` over the plain relation. `TcpTopRel` does not say what a CLOSED row
keeps, so `ends` gives it at the witness. -/
theorem call_receive
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (ends : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey deviceMtu s cs l →
      ∀ row, SlotSome mem s nm.row row → RowEnd (bufLaw laws) row (cs (slotRecordId nm.row row)))
    (numbered : ∀ row, SlotSome mem s nm.row row → row.generation ≠ 0#u64 →
      slotRecordId nm.row row ∈ names (toHostLog l)) :
    CallObl mem laws config key cookieKey deviceMtu s l h now (.ReceiveRead nm count, data) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (call_receive_records now nm count data hrel hreads hrows hnb hdue (ends cs hreads hrows)
    numbered).records.toCallObl

#print axioms call_receive
end TcpLayerTopDataRecv
