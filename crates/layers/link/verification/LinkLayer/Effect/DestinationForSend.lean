import Library
import FictionetLayerLink
import LinkLayer.Effect.RememberNeighbour

/-! # `Link::destination_for_send`, the one place proofs read it

`destination_for_send` answers the link address a frame to the next hop
goes to, as `destination_slot` reads it, and when it was read from an IPv4
neighbour place remembers the place (`remember_neighbour`); it changes
nothing else.

`destination_for_send_effect` states a run as `DestinationForSendRun`. It
is the only proof that unfolds `Link.destination_for_send`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The effect relation of `destination_for_send`. -/
inductive DestinationForSendRun (s : Link M A N O N6 R6 D6 Ow OU) (hop : fictionet_core.addresses.Address) :
    Option (Std.Array U8 6#usize) × Link M A N O N6 R6 D6 Ow OU → Prop
  /-- No IPv4 neighbour place read: the link unchanged. -/
  | kept {d : Option (Std.Array U8 6#usize)} {slot : Usize}
      (slotted : Link.destination_slot mem s hop = ok (d, slot))
      (noPlace : slot = core.num.Usize.MAX) :
      DestinationForSendRun s hop (d, s)
  /-- Read from the IPv4 neighbour place `slot`: remembered. -/
  | remembered {d : Option (Std.Array U8 6#usize)} {slot : Usize} {s' : Link M A N O N6 R6 D6 Ow OU}
      (slotted : Link.destination_slot mem s hop = ok (d, slot))
      (place : slot ≠ core.num.Usize.MAX)
      (remember : Link.remember_neighbour mem s slot = ok s') :
      DestinationForSendRun s hop (d, s')

/-- The body once `destination_slot` read `d` at `slot`. -/
private theorem destination_for_send_slotted {s : Link M A N O N6 R6 D6 Ow OU}
    {hop : fictionet_core.addresses.Address} {d : Option (Std.Array U8 6#usize)} {slot : Usize}
    (slotted : Link.destination_slot mem s hop = ok (d, slot)) :
    Link.destination_for_send mem s hop =
      (if (slot != core.num.Usize.MAX) = true then do
        let s' ← Link.remember_neighbour mem s slot
        ok (d, s')
      else ok (d, s)) := by
  unfold Link.destination_for_send
  rw [slotted, Std.bind_ok]
  rfl

theorem destination_for_send_to_run {s : Link M A N O N6 R6 D6 Ow OU}
    {hop : fictionet_core.addresses.Address}
    {r : Option (Std.Array U8 6#usize) × Link M A N O N6 R6 D6 Ow OU}
    (h : Link.destination_for_send mem s hop = ok r) :
    DestinationForSendRun mem s hop r := by
  have h' := h
  unfold Link.destination_for_send at h'
  obtain ⟨⟨d, slot⟩, slotted, -⟩ := Library.bind_ok_inv h'
  rw [destination_for_send_slotted mem slotted] at h
  by_cases noPlace : slot = core.num.Usize.MAX
  · have cond : (slot != core.num.Usize.MAX) = false := by simp [noPlace]
    rw [cond] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
    exact .kept slotted noPlace
  · have cond : (slot != core.num.Usize.MAX) = true := by simpa using noPlace
    rw [cond] at h
    simp only [↓reduceIte] at h
    obtain ⟨s', remember, h⟩ := Library.bind_ok_inv h
    cases Result.ok_injective h
    exact .remembered slotted noPlace remember

theorem destination_for_send_of_run {s : Link M A N O N6 R6 D6 Ow OU}
    {hop : fictionet_core.addresses.Address}
    {r : Option (Std.Array U8 6#usize) × Link M A N O N6 R6 D6 Ow OU}
    (run : DestinationForSendRun mem s hop r) :
    Link.destination_for_send mem s hop = ok r := by
  cases run with
  | @kept _ slot slotted noPlace =>
    have cond : (slot != core.num.Usize.MAX) = false := by simp [noPlace]
    rw [destination_for_send_slotted mem slotted, cond]
    rfl
  | @remembered _ slot _ slotted place remember =>
    have cond : (slot != core.num.Usize.MAX) = true := by simpa using place
    rw [destination_for_send_slotted mem slotted, cond]
    simp only [↓reduceIte, remember, Std.bind_ok]

theorem destination_for_send_effect (s : Link M A N O N6 R6 D6 Ow OU)
    (hop : fictionet_core.addresses.Address)
    (r : Option (Std.Array U8 6#usize) × Link M A N O N6 R6 D6 Ow OU) :
    Link.destination_for_send mem s hop = ok r ↔ DestinationForSendRun mem s hop r :=
  ⟨destination_for_send_to_run mem, destination_for_send_of_run mem⟩

/-- Only the hint of an IPv4 neighbour is written. -/
theorem destination_for_send_frame {mem : memory.Memory M A N O N6 R6 D6 Ow OU} {s s' : Link M A N O N6 R6 D6 Ow OU}
    {hop : fictionet_core.addresses.Address} {o : Option (Std.Array U8 6#usize)}
    (run : Link.destination_for_send mem s hop = ok (o, s')) : s' = { s with neighbour_hint := s'.neighbour_hint } := by
  cases destination_for_send_to_run mem run with
  | kept => rfl
  | remembered _ _ remember => exact ((remember_neighbour_effect mem _ _ _).mp remember).frame

end LinkEffect
