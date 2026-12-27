import FictionetLayerUdp

/-! # `Queue::new`: an empty queue on the memory given -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

/-- `Queue::new` makes a queue with no datagram in it, on the entries and octets given. -/
theorem queue_new_eq {M P : Type} (mR : core.convert.AsRef M (Slice Meta)) (mM : core.convert.AsMut M (Slice Meta))
    (pR : core.convert.AsRef P (Slice U8)) (pM : core.convert.AsMut P (Slice U8)) (entries : M) (payload : P) :
    Queue.new mR mM pR pM entries payload =
      ok { «meta» := entries, payload, start := 0#usize, len := 0#usize, tail := 0#usize } := by
  unfold Queue.new
  rfl

end UdpLayerTop
