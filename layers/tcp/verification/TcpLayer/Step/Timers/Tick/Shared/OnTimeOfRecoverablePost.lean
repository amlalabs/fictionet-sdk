import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersTickShared

theorem onTime_of_recoverable_post {E B U W D : Type} (r : Rfc E B U W D)
    {l es : List E} {t1 t2 : Nat}
    (hrec : r.Recoverable (l ++ es) t1) :
    OnTime r l es t1 t2 :=
  fun _ => hrec

#print axioms onTime_of_recoverable_post
end TcpLayerTopTimersTickShared
