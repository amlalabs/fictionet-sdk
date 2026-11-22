import FictionetLayerUdp
import LayerRfc

/-! # The UDP layer in the call form

The pieces of `layers/udp`'s top theorem (`Machines.Calls.MeetsRfc` against
`Udp.Host.form`) that hold of the layer as a whole.

* `pads_nothing`: UDP's header answers no least length beyond its own, in
  every state (`Calls.PadsNothing`), which the joins need of every layer
  above the link. UDP takes no unit from above through the trait (its
  request is core's `NoUnit`, which has no value), so it never answers a
  header at all. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

/-- UDP pads nothing behind it: no request reaches its `header`. -/
theorem pads_nothing {X M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (Pr : Udp X M P R → Prop) :
    PadsNothing
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8TransportErrorSharedASliceU8IcmpMessageFromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        ⟨refM, mutM, refP, mutP, rowsI⟩) Pr :=
  fun _ rq _ _ _ => nomatch rq

#print axioms pads_nothing

end UdpLayerTop
