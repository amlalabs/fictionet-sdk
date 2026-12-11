import FictionetLayerLink
import Library

/-! # `Link::destination_slot`: two facts the hint proofs read

An IPv4 next hop the hint holds is answered from the hint before any other
test, with no place; an IPv6 next hop is never answered with a place. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- An IPv4 next hop the hint holds at the link's time is answered from the
hint, with no place. -/
theorem destination_slot_v4_cached (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s : Link M A N O N6 R6 D6 Ow OU) (a : Std.Array U8 4#usize) (link : Std.Array U8 6#usize)
    (cached : Link.cached_link mem s (core.num.U32.from_be_bytes a) s.now = ok (some link)) :
    Link.destination_slot mem s (.V4 a) = ok (some link, core.num.Usize.MAX) := by
  unfold Link.destination_slot
  simp only [lift, Std.bind_ok]
  rw [cached, Std.bind_ok]

/-- An IPv6 next hop is answered with no place. -/
theorem destination_slot_v6_slot (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s : Link M A N O N6 R6 D6 Ow OU} {a : Std.Array U8 16#usize}
    {d : Option (Std.Array U8 6#usize)} {slot : Usize}
    (run : Link.destination_slot mem s (.V6 a) = ok (d, slot)) : slot = core.num.Usize.MAX := by
  unfold Link.destination_slot at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · exact (Prod.mk.inj (Library.ok_inj run)).2.symm
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      exact (Prod.mk.inj (Library.ok_inj run)).2.symm
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      exact (Prod.mk.inj (Library.ok_inj run)).2.symm

end LinkEffect
