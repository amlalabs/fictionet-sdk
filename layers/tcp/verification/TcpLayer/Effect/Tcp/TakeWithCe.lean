import FictionetLayerTcp

/-! # `Tcp::take_with_ce`, the one place proofs read it

`take_with_ce` takes a segment whose IP header may carry the ECN CE mark: a
marked segment goes the general way (`take_general` with `ce` set), an
unmarked one through `take`, which tries the fast path first.
`take_with_ce_eq` states it and is the only proof that unfolds
`Tcp.take_with_ce`; proofs rewrite with it.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeWithCe

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The effect lemma of `Tcp::take_with_ce`: a CE-marked segment goes to
`take_general`, any other to `take`. -/
theorem take_with_ce_eq (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) :
    Tcp.take_with_ce mem s network bytes syns ce now =
      if ce then Tcp.take_general mem s network bytes syns true now
      else Tcp.take mem s network bytes syns now := by
  unfold Tcp.take_with_ce
  rfl

end TcpLayerTakeWithCe
