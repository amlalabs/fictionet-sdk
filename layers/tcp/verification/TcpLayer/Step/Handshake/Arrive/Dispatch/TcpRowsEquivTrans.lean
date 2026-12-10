import TcpProtoSpec.WireRoundTrip
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveDispatch

open TcpLayerScoreboard (ok_inj bind_ok_inv)

variable {M Bf Rn Rw Ow : Type}

private theorem tcpRowsEquiv_trans {mem : memory.Memory M Bf Rn Rw Ow}
    {s1 s2 s3 : Tcp M Bf Rn Rw Ow}
    (h12 : TcpRowsEquiv mem s1 s2) (h23 : TcpRowsEquiv mem s2 s3) :
    TcpRowsEquiv mem s1 s3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18⟩ := h12
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18⟩ := h23
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6,
    a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12,
    a13.trans b13, fun j => (a14 j).trans (b14 j), a15.trans b15, a16.trans b16, a17.trans b17, a18.trans b18⟩

end TcpLayerTopHandshakeArriveDispatch
