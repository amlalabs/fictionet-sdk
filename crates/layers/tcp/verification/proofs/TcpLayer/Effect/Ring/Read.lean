import FictionetLayerTcp

/-! # A ring whose storage is as long as its size says (`RingRead`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The storage reads as many octets as the ring's size says. -/
def RingRead {B : Type} (iR : core.convert.AsRef B (Slice U8)) (r : ring.Ring B) : Prop :=
  ∀ octets, iR.as_ref r.storage = ok octets → octets.length = r.size.val

end TcpEffect
