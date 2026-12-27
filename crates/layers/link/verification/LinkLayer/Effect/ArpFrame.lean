import LinkLayer.Inv.State.Memory
import Library

/-! # ARP frame admission

The link processes a frame when the owed queue has space. When the queue is
full, due timers and pruning get a chance to make room first. -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState

set_option autoImplicit false

namespace LinkEffect

theorem arp_frame_eq (s : ArrayLink) (p : Slice U8) :
    Link.arp_frame Mem s p = (do
      let settled ← if s.owed_len = 8#usize then do
        let timed ← if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s
        discovery.Link.prune_owed Mem timed s.now
      else ok s
      if settled.owed_len = 8#usize then ok settled else Link.arp Mem settled s.now p) := by
  have capacity (state : ArrayLink) : state.owed.to_slice.len = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Array.val_to_slice]
  simp only [Link.arp_frame, array_as_ref_eq, Std.bind_ok, capacity]

/-- A frame preserves any property preserved by its timer, prune and receive steps. -/
theorem arp_frame_preserves {P : ArrayLink → Prop} {s s' : ArrayLink} {p : Slice U8}
    (initial : P s)
    (timers : ∀ {before after now}, P before →
      discovery.Link.timers Mem before now = ok after → P after)
    (prune : ∀ {before after now}, P before →
      discovery.Link.prune_owed Mem before now = ok after → P after)
    (receive : ∀ {before after now}, P before →
      Link.arp Mem before now p = ok after → P after)
    (run : Link.arp_frame Mem s p = ok s') : P s' := by
  rw [arp_frame_eq] at run
  obtain ⟨settled, settle, finish⟩ := Library.bind_ok_inv run
  have ready : P settled := by
    split at settle
    · obtain ⟨timed, tick, cleanup⟩ := Library.bind_ok_inv settle
      apply prune _ cleanup
      split at tick
      · exact timers initial tick
      · exact (Result.ok_injective tick) ▸ initial
    · exact (Result.ok_injective settle) ▸ initial
  split at finish
  · exact (Result.ok_injective finish) ▸ ready
  · exact receive ready finish

end LinkEffect
