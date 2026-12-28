import UdpLayer.Lemmas.RingRemoved
import UdpLayer.Top.Waiting

/-! # A queue one datagram was taken out of -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- What `remove` leaves of a queue `q` of the entries `es`, the one with
`before` older ones taken out. -/
structure RemoveOut (q : Queue M P) (es : List Meta) (met : Slice Meta) (pay : Slice U8) (before : Usize)
    (q' : Queue M P) (es' : List Meta) (met' : Slice Meta) (pay' : Slice U8) : Prop where
  /-- The call. -/
  call : Queue.remove refM mutM refP mutP q before = ok q'
  /-- The queue holds `es'`. -/
  view : View refM refP q' es' met' pay'
  /-- It has as many places. -/
  places : met'.length = met.length
  /-- It has as many octets. -/
  size : pay'.length = pay.length
  /-- `es'` are the other datagrams, in their order. -/
  others : es'.map (waitingOf pay'.val) = (es.map (waitingOf pay.val)).eraseIdx before.val
  /-- The runs are packed if they were. -/
  packed : UdpRing.Packed pay.length (es.map run) → UdpRing.Packed pay.length (es'.map run)
  /-- An octet no run held stays, and no run holds it. -/
  free : ∀ k, UdpRing.Free (es.map run) k → UdpRing.Free (es'.map run) k ∧ pay'.val[k]? = pay.val[k]?

end UdpQueue
