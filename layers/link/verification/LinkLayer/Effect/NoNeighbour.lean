import FictionetLayerLink

/-! # The constants the ARP table proofs read

The empty ARP row and the empty hint, and the Ethernet header and minimum
frame lengths. -/

open Aeneas Aeneas.Std
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

theorem no_neighbour_kept : NO_NEIGHBOUR.kept = .Empty := by unfold NO_NEIGHBOUR; rfl

theorem no_neighbour_until : NO_NEIGHBOUR.until = 0#u64 := by unfold NO_NEIGHBOUR; rfl

theorem empty_hint_until : NeighbourHint.EMPTY.until = 0#u64 := by unfold NeighbourHint.EMPTY; rfl

theorem header_val : HEADER.val = 14 := by unfold HEADER; rfl

theorem min_frame_val : MIN_FRAME.val = 60 := by unfold MIN_FRAME; rfl

end LinkEffect
