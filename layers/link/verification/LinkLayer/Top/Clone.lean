import CoreProofs.Lemmas.Copies
import Entropy.Ops
import LinkLayer.Inv.State.Invariant

/-! # `clone` of the link layer

A clone of the link layer is the layer itself: the neighbours, the routers,
the frames owed, the timers, and the state of both random streams, so both
copies draw the same random values next.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link Machines.Storage

namespace LinkClone

theorem hint_copies : Copies NeighbourHint.Insts.CoreCloneClone := by
  intro x
  have h : core.array.CloneArray.clone core.clone.CloneU8 x.link = ok x.link :=
    copies_array (c := core.clone.CloneU8) (fun _ => rfl) _ x.link
  simp [NeighbourHint.Insts.CoreCloneClone.clone, h, lift]

theorem when_copies : Copies When.Insts.CoreCloneClone := fun _ => rfl

theorem enabled_copies : Copies nd.Enabled.Insts.CoreCloneClone := fun _ => rfl

section

variable {M A N Own N6 R6 D6 Owed OwedUp : Type}
  (memory : memory.Memory M A N Own N6 R6 D6 Owed OwedUp)

theorem nd_copies {m : core.clone.Clone M} {own : core.clone.Clone Own}
    {n6 : core.clone.Clone N6} {r6 : core.clone.Clone R6} {d6 : core.clone.Clone D6}
    (hown : Copies own) (hn6 : Copies n6) (hr6 : Copies r6) (hd6 : Copies d6) :
    Copies (nd.Nd.Insts.CoreCloneClone m memory own n6 r6 d6) := by
  intro x
  have hown := hown x.own
  have hn6 := hn6 x.cache
  have hr6 := hr6 x.routers
  have hd6 := hd6 x.dests
  have hrs : When.Insts.CoreCloneClone.clone x.last_rs = ok x.last_rs := when_copies x.last_rs
  have hns : When.Insts.CoreCloneClone.clone x.ns_unheld = ok x.ns_unheld :=
    when_copies x.ns_unheld
  have hon : nd.Enabled.Insts.CoreCloneClone.clone x.enabled = ok x.enabled :=
    enabled_copies x.enabled
  simp [nd.Nd.Insts.CoreCloneClone.clone, hown, hn6, hr6, hd6, lift,
    EntropyProofs.clone_spec, hrs, hns, hon]

/-- A clone of the link layer is the layer, on any memory whose own `Clone`
copies. -/
theorem link_copies {m : core.clone.Clone M} {a : core.clone.Clone A} {n : core.clone.Clone N}
    {own : core.clone.Clone Own} {n6 : core.clone.Clone N6} {r6 : core.clone.Clone R6}
    {d6 : core.clone.Clone D6} {owed : core.clone.Clone Owed} {up : core.clone.Clone OwedUp}
    (ha : Copies a) (hn : Copies n) (hown : Copies own) (hn6 : Copies n6) (hr6 : Copies r6)
    (hd6 : Copies d6) (howed : Copies owed) (hup : Copies up) :
    Copies (Link.Insts.CoreCloneClone memory
      (nd.Nd.Insts.CoreCloneClone m memory own n6 r6 d6) a n owed up) := by
  intro x
  have hnd : nd.Nd.Insts.CoreCloneClone.clone m memory own n6 r6 d6 x.nd = ok x.nd :=
    nd_copies memory (m := m) hown hn6 hr6 hd6 x.nd
  have hhint : NeighbourHint.Insts.CoreCloneClone.clone x.neighbour_hint = ok x.neighbour_hint :=
    hint_copies x.neighbour_hint
  have ha1 := ha x.addresses
  have ha2 := ha x.ipv4_broadcasts
  have hn := hn x.neighbours
  have howed := howed x.owed
  have hup := hup x.owed_up
  simp [Link.Insts.CoreCloneClone.clone, hnd, hhint, ha1, ha2, hn, howed, hup]

end

private theorem copies_of_spec {T : Type} {c : core.clone.Clone T}
    (h : ∀ v, c.clone v ⦃ fun v' => v' = v ⦄) : Copies c := by
  intro v
  have h := h v
  cases r : c.clone v <;> simp_all

/-- The same on the link layer's own arrays, with no hypothesis. -/
theorem arrays_copies : Copies (Link.Insts.CoreCloneClone
    memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
    (nd.Nd.Insts.CoreCloneClone memory.Arrays.Insts.CoreCloneClone
      memory.Arrays.Insts.Fictionet_layer_linkMemoryMemoryArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32
      (core.clone.CloneArray 4#usize nd.Own.Insts.CoreCloneClone)
      (core.clone.CloneArray 8#usize nd.Neighbour6.Insts.CoreCloneClone)
      (core.clone.CloneArray 2#usize nd.Router6.Insts.CoreCloneClone)
      (core.clone.CloneArray 8#usize nd.Dest6.Insts.CoreCloneClone))
    (core.clone.CloneArray 4#usize core.clone.CloneU32)
    (core.clone.CloneArray 8#usize Neighbour.Insts.CoreCloneClone)
    (core.clone.CloneArray 8#usize Owed.Insts.CoreCloneClone)
    (core.clone.CloneArray 32#usize OwedUp.Insts.CoreCloneClone)) :=
  link_copies _ (copies_array (fun _ => rfl) _)
    (copies_array (copies_of_spec LinkLayerState.nb_clone_eq) _)
    (copies_array (copies_of_spec LinkLayerState.own_clone_eq) _)
    (copies_array (copies_of_spec LinkLayerState.nb6_clone_eq) _)
    (copies_array (copies_of_spec LinkLayerState.router6_clone_eq) _)
    (copies_array (copies_of_spec LinkLayerState.dest6_clone_eq) _)
    (copies_array (fun _ => rfl) _)
    (copies_array (copies_of_spec LinkLayerState.up_clone_eq) _)

end LinkClone
