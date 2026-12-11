import FictionetLayerLink
import Library
import LinkLayer.Record.SameTactic

/-! # `Link::pop_owed`: the parts it changes

`Link::pop_owed` takes a frame off the ring of frames owed: it changes the
ring, its start and its length, and keeps every other part of the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- `Link::pop_owed` changes the ring of frames owed, its start and its length alone. -/
theorem pop_owed_keeps_parts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {offset : Usize} {item : Owed}
    (run : Link.pop_owed mem s offset = ok (item, s')) :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  unfold Link.pop_owed at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  frame_same

end LinkEffect
