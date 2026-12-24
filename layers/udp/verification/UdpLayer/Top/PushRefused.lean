import UdpLayer.Lemmas.QueueEntries

/-! # A refused push changes nothing

A layer above that calls `Queue::push` reads this statement. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

/-- A push that found no room leaves the queue as it was. -/
theorem push_refused {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)} {q q' : Queue M P} {loc rem : fictionet_core.addresses.Address}
    {port : U16} {entry : Entry} {data : Slice U8}
    (push : Queue.push refM mutM refP mutP q loc rem port entry data = ok (false, q')) : q' = q :=
  UdpQueue.push_refused refM mutM refP mutP push

end UdpLayerTop
