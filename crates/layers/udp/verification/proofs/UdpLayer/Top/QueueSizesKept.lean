import UdpLayer.Lemmas.QueueSizes

/-! # A send changes no size of the queue's memory -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp
open UdpLayerRfc (Lawful)

set_option autoImplicit false

namespace UdpLayerTop

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
  {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {q after : Queue M P}
  {here there : fictionet_core.addresses.Address} {port : U16} {entry : Entry}

theorem reserve_keeps_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {len : Usize} {place : Option Usize}
    (run : Queue.reserve refM mutM refP mutP q here there port entry len = ok (place, after)) :
    UdpQueue.SameSizes refM refP q after :=
  UdpQueue.reserve_sizes metas payloads _ run

theorem push_keeps_sizes (metas : Lawful refM mutM) (payloads : Lawful refP mutP) {options data : Slice U8} {pushed : Bool}
    (run : Queue.push refM mutM refP mutP q here there port entry options data = ok (pushed, after)) :
    UdpQueue.SameSizes refM refP q after :=
  UdpQueue.push_sizes metas payloads _ run

end UdpLayerTop
