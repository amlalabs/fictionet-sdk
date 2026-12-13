import Library
import FictionetLayerLink
import LinkLayer.Effect.Decide
import LinkLayer.Effect.RememberNeighbour

/-! # Link send preparation and its neighbour hint

Both translated entry points make the same prepared decision. The stack
reads the destination MAC from it and the layer join reads the header
lengths. Their resulting Link states are identical. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

private def asSendTo : layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal → SendTo
  | .Now header => .Now header.requested
  | .Later => .Later
  | .Never why => .Never why

private def asDevice : layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal → Sending
  | .Now header => .Now { len := header.len, requested := (), least := header.least }
  | .Later => .Later
  | .Never why => .Never why

/-- The native send and layer header return the same complete Link state
from one translated preparation, including the resolved neighbour hint. -/
theorem send_to_header (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (answer : layer.Sending (Std.Array U8 6#usize) fictionet_interface_datagrams.SendRefusal)
    (next : Link M A N O N6 R6 D6 Ow OU)
    (prepared : Link.prepare_header mem s rq = ok (answer, next)) :
    Link.send_to mem s rq = ok (asSendTo answer, next) ∧
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (asDevice answer, next) := by
  unfold Link.send_to Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
  cases answer <;> simp only [prepared, bind_ok, uncurry_apply_pair, asSendTo, asDevice, and_self]

theorem send_to_header_now (s next : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (len least : Usize) (mac : Std.Array U8 6#usize)
    (prepared : Link.prepare_header mem s rq = ok (.Now ⟨len, mac, least⟩, next)) :
    Link.send_to mem s rq = ok (.Now mac, next) ∧
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq =
      ok (.Now ⟨len, (), least⟩, next) :=
  send_to_header mem s rq _ next prepared

/-- The header's state change either leaves Link alone or writes only the
hint built from the slot that resolved the IPv4 destination. -/
theorem prepare_header_frame (s next : Link M A N O N6 R6 D6 Ow OU)
    (rq : fictionet_interface_packets.Frame U32) (answer : _)
    (prepared : Link.prepare_header mem s rq = ok (answer, next)) :
    s = next ∨ ∃ slot, RememberNeighbourRun mem s slot next := by
  unfold Link.prepare_header at prepared
  obtain ⟨decision, _, step⟩ := Library.bind_ok_inv prepared
  cases decision with
  | Later => simp at step; exact Or.inl step.2
  | Never why => simp at step; exact Or.inl step.2
  | Now header =>
    obtain ⟨len, ⟨mac, slot⟩, least⟩ := header
    change (if (slot != core.num.Usize.MAX) = true then
        Std.bind (Link.remember_neighbour mem s slot)
          (fun remembered => ok (.Now ⟨len, mac, least⟩, remembered))
      else ok (.Now ⟨len, mac, least⟩, s)) = ok (answer, next) at step
    split at step
    ·
      obtain ⟨_, remembered, result⟩ := Library.bind_ok_inv step
      cases Result.ok_injective result
      exact Or.inr ⟨slot, (remember_neighbour_effect mem _ _ _).mp remembered⟩
    · simp at step
      exact Or.inl step.2

/-- A waiting or refused decision leaves the neighbour hint and all other
Link state unchanged. -/
theorem header_without_destination
    (s : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.Frame U32)
    (answer : Sending) (run : HeaderRun mem s rq answer)
    (noFrame : ∀ hd, answer ≠ .Now hd) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header mem s rq = ok (answer, s) := by
  obtain ⟨mac, slot, decided⟩ := decide_of_header mem run
  have decision := decide_of_run mem decided
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Link.prepare_header
  cases answer with
  | Now hd => exact False.elim (noFrame hd rfl)
  | Later => simp only [decision, placed, bind_ok, uncurry_apply_pair]
  | Never why => simp only [decision, placed, bind_ok, uncurry_apply_pair]

#print axioms send_to_header_now
#print axioms prepare_header_frame
#print axioms header_without_destination

end LinkEffect
