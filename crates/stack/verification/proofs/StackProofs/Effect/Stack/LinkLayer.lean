import StackProofs.Acceptance.OnMemory
import FictionetStack.Groups.link_layer
import LinkLayer.Top.New
import StackProofs.Lemmas.Driven.IpMemory

/-! # `link_layer`, the one place proofs read it

`link_layer` is `Link::new` with the default settings on the memory it is given. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackEffect

/-- The settings `link_layer` gives the link: the default ones, for as many neighbours as the memory has places. -/
def linkConfig (arenas : lm.Arenas) : fictionet_layer_link.memory.Config :=
  { fictionet_layer_link.memory.Config.DEFAULT with
    neighbours := arenas.neighbours.to_slice.len, neighbours6 := arenas.neighbours6.to_slice.len }

/-- Memory a host's link can be made on: a place for a neighbour of each family beside the default routers, and one
for each notice. -/
structure LinkRoom (arenas : lm.Arenas) : Prop where
  neighbours : 0 < arenas.neighbours.val.length
  neighbours6 : fictionet_layer_link.nd.ROUTERS6.val < arenas.neighbours6.val.length
  notices : arenas.neighbours.val.length + arenas.neighbours6.val.length +
    fictionet_layer_link.memory.Config.DEFAULT.upward_notices.val ≤ arenas.owed_up.val.length

theorem link_layer_eq (arenas : lm.Arenas) (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : U32)
    (sources : fictionet_layer_link.Sources) :
    link_layer lm.mem arenas medium address mtu sources =
      fictionet_layer_link.Link.new lm.mem (linkConfig arenas) arenas medium address sources mtu := by
  unfold link_layer
  simp only [link_places, Std.bind_ok]
  rfl

/-- `link_layer` always answers. It makes a link exactly on memory with room for one, at an MTU of 68 to 65535 octets
and with a hardware address a station may have. -/
theorem link_layer_answers (arenas : lm.Arenas) (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize)
    (mtu : U32) (sources : fictionet_layer_link.Sources) :
    ∃ made, link_layer lm.mem arenas medium address mtu sources = ok made ∧
      (made.isSome ↔ LinkRoom arenas ∧ 68 ≤ mtu.val ∧ mtu.val ≤ 65535 ∧
        LinkEffect.isInvalidEthAddress medium address = false) := by
  have rows := LinkLayerState.nb_slice_len arenas.neighbours
  have cache := LinkLayerState.cache_slice_len arenas.neighbours6
  rw [link_layer_eq]
  by_cases room : LinkRoom arenas
  · obtain ⟨_, laid, fit⟩ := LinkLayerState.host_fits arenas rows (by rw [rows]; exact room.neighbours) cache
      (by rw [cache]; exact room.neighbours6) (by rw [rows, cache]; exact room.notices)
    simpa only [linkConfig, room, true_and] using LinkLayerState.link_new_answers laid fit
      (by simp [LinkEffect.default_config_eq, LinkEffect.unreachable_default_ms_eq]) medium address sources mtu
  · obtain ⟨layout, laid⟩ := LinkLayerState.layout_answers (linkConfig arenas)
    obtain ⟨fits, ran⟩ := LinkLayerState.fit_answers arenas layout
    cases fits with
    | true =>
      obtain ⟨neighbours, neighbours6, notices⟩ := LinkLayerState.places_of_fit laid ran
      exact absurd ⟨neighbours, by rwa [LinkEffect.routers6_eq], notices⟩ room
    | false => exact ⟨none, LinkEffect.link_new_of_run _ _ _ _ _ _ _ _ (.unfit laid ran), by simp [room]⟩

end StackEffect
