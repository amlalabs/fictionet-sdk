import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::set_addresses`: the parts it changes

`Link::set_addresses` replaces the IPv4 addresses and their count, and
keeps every other part of the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::set_addresses` changes the IPv4 addresses and their count alone. -/
theorem set_addresses_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {addresses : Slice U32} {n : Usize}
    (run : Link.set_addresses mem s addresses = ok (n, s')) :
    LinkRecord.Keeps [.addresses, .addressesLen] s s' := by
  unfold Link.set_addresses at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  frame_same

end LinkEffect
