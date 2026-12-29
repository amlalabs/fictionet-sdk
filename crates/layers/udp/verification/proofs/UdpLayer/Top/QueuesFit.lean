import Library
import FictionetLayerUdp

/-! # The queues of a socket, of the sizes a configuration asks for

`Udp::new` makes a host only of sockets whose queues are so. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- The most entries or octets a queue may have. -/
theorem half_max : ∃ half : Usize, core.num.Usize.MAX / 2#usize = ok half ∧
    half.val = Usize.max / 2 := by
  obtain ⟨half, run, value⟩ := Library.ok_of_spec
    (Usize.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide))
  refine ⟨half, run, ?_⟩
  have two : (2#usize).val = 2 := rfl
  have top : (core.num.Usize.MAX).val = Usize.max := by scalar_tac
  rw [value, two, top]

variable {M P : Type} (refM : core.convert.AsRef M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))

/-- The slices behind a socket's receive and send queues. -/
structure QueueSlices where
  /-- The receive queue's metadata. -/
  rxm : Slice Meta
  /-- The receive queue's payload. -/
  rxp : Slice U8
  /-- The send queue's metadata. -/
  txm : Slice Meta
  /-- The send queue's payload. -/
  txp : Slice U8

/-- The slices `o` are those of socket `sock`'s queues: each metadata slice has
`entries` places, each payload slice `bytes`, and none more than `half`. -/
structure QueuesFit (sock : Socket M P) (entries bytes half : Nat) (o : QueueSlices) :
    Prop where
  /-- The receive queue's metadata. -/
  rx_meta : refM.as_ref sock.rx.meta = ok o.rxm
  /-- The receive queue's payload. -/
  rx_payload : refP.as_ref sock.rx.payload = ok o.rxp
  /-- The send queue's metadata. -/
  tx_meta : refM.as_ref sock.tx.meta = ok o.txm
  /-- The send queue's payload. -/
  tx_payload : refP.as_ref sock.tx.payload = ok o.txp
  /-- The receive metadata holds `entries` places. -/
  rx_entries : o.rxm.length = entries
  /-- The receive metadata fits `half`. -/
  rx_meta_half : o.rxm.length ≤ half
  /-- The send metadata holds `entries` places. -/
  tx_entries : o.txm.length = entries
  /-- The send metadata fits `half`. -/
  tx_meta_half : o.txm.length ≤ half
  /-- The receive payload holds `bytes` octets. -/
  rx_bytes : o.rxp.length = bytes
  /-- The receive payload fits `half`. -/
  rx_payload_half : o.rxp.length ≤ half
  /-- The send payload holds `bytes` octets. -/
  tx_bytes : o.txp.length = bytes
  /-- The send payload fits `half`. -/
  tx_payload_half : o.txp.length ≤ half

end UdpLayerSim
