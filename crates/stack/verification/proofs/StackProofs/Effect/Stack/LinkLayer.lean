import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.link_layer
import LinkLayer.Top.New
import StackProofs.Lemmas.Driven.IpMemory

/-! # `link_layer`, the one place proofs read it

`link_layer` is `Link::new` on fresh arrays of the default sizes. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- What `link_layer` answers is what `Link::new` answers on the fresh arrays. -/
theorem link_layer_new {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize} {mtu : U32}
    {sources : fictionet_layer_link.Sources} {made : Option lm.State}
    (run : link_layer lm.mem medium address mtu sources = ok made) :
    ∃ arenas : LinkLayerState.ArrayArenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
          ok arenas ∧
        fictionet_layer_link.Link.new lm.mem fictionet_layer_link.memory.Config.DEFAULT arenas medium
          address sources mtu = ok made := by
  unfold link_layer at run
  exact Library.bind_ok_inv run

/-- `link_layer` always answers, and makes a link exactly at an MTU of 68 to 65535 octets with a hardware
address a station may have. -/
theorem link_layer_answers (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : U32)
    (sources : fictionet_layer_link.Sources) :
    ∃ made, link_layer lm.mem medium address mtu sources = ok made ∧
      (made.isSome ↔ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
        LinkEffect.isInvalidEthAddress medium address = false) := by
  unfold link_layer
    fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays
  simp only [Std.bind_ok]
  exact LinkLayerState.link_new_answers _ medium address sources mtu

end StackEffect
