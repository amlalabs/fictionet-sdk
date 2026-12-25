import FictionetLayerUdp.Groups.bootstrap_send

/-! # `bootstrap_send`, the one place proofs read it

`bootstrap_send_eq` states its answer: whether a datagram goes from 0.0.0.0 under the socket's
permission. This is the only file that unfolds it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- What `bootstrap_send` answers: the socket holds the permission, the
datagram was queued from 0.0.0.0, and it goes to 255.255.255.255. -/
def bootSendOf (bs : Bootstrap) (l r : fictionet_core.addresses.Address) : Bool :=
  match bs, l, r with
  | .Acquiring, .V4 s, .V4 d =>
      decide (core.num.U32.from_be_bytes s = 0#u32) &&
        decide (core.num.U32.from_be_bytes d = core.num.U32.MAX)
  | _, _, _ => false

theorem bootstrap_send_eq (bs : Bootstrap) (l r : fictionet_core.addresses.Address) :
    bootstrap_send bs l r = ok (bootSendOf bs l r) := by
  unfold bootstrap_send bootSendOf
  cases bs <;> rcases l with s | s <;> rcases r with d | d <;> simp [lift]

end UdpLayerRfc
