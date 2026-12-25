import LinkLayer.Effect.Entry
import LinkLayer.Lemmas.Arp.EmptySpaced
import LinkLayer.Lemmas.Arp.Hint.Coherent

/-! # Every call keeps an empty row's last request a second old -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

theorem emptySpacedKeeper : Keeper fun s => EmptySpacedAt s.neighbours s.now where
  unch h same step := h.of_rows same.1 step.clock.not_back
  dfs h run := h.destination run
  resolve4 h _ run := h.resolve4 run
  requestHeader h run := h.requestHeader run
  writeRequest h run := h.writeRequest run
  failDueArp h clock run := h.failDueArp clock run
  arp _ h run := h.arp run
  notice _ _ h := h

/-- A new link's rows name no request. -/
theorem EmptySpacedAt.new {config : memory.Config} {arenas : ArrayArenas} {medium : Medium}
    {address : Std.Array U8 6#usize} {sources : Sources} {deviceMtu : U32} {s : ArrayLink}
    (ran : Link.new Mem config arenas medium address sources deviceMtu = ok (some s)) : EmptySpacedAt s.neighbours s.now := by
  intro n member _ a asked
  rw [link_new_rows config arenas medium address sources deviceMtu s ran] at member
  rw [List.eq_of_mem_replicate member] at asked
  simp [LinkEffect.no_neighbour_eq] at asked

end LinkLayerArp
