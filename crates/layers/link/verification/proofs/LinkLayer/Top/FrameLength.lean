import LinkLayer.Effect.Header
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.RequestHeader
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Step.Called

/-! # How long the frames are that the link asks the device for

A frame of the link's own (`prepare`) has at most 102 octets: an ARP packet padded to 60, or a Neighbor
Discovery message with one option. A frame for a unit of the layer above (`header`) is the unit behind
14 octets, padded to 60, or on a bare IP device the unit alone. So a longer frame is a longer unit. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem request_length {now : U64} {s s_ : lm.State}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (tail : PrepareArp lm.mem now s (some hd) s_) :
    hd.len.val = 60 ∧ hd.least.val = 0 := by
  cases tail with
  | request _ ran =>
    cases (request_header_effect lm.mem s (some hd) s_).mp ran with
    | scanned _ _ scan =>
      obtain ⟨-, rfl, -⟩ := scan.ready_of_some
      exact ⟨by simp [LinkEffect.min_frame_eq], rfl⟩

/-- **A frame of the link's own has at most 102 octets**, whatever the link has to send. -/
theorem prepare_length {config : memory.Config} {defers : Prop} {s s_ : lm.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (called : LinkCalled config defers s)
    (ran : lm.layer.prepare s now = ok (some hd, s_)) : hd.len.val ≤ 102 ∧ hd.least.val = 0 := by
  have own := (called.prepare ran).ready.1.own_len
  cases (prepare_effect lm.mem s now (some hd) s_).mp ran with
  | @owed _ _ _ _ _ owed _ _ _ _ _ length =>
    obtain ⟨_, post⟩ := LinkLayerNdWire.owed_len_of_spec owed
    obtain rfl := Library.ok_inj (post.run.symm.trans length)
    exact ⟨post.len_le, rfl⟩
  | nd _ _ _ _ length _ =>
    obtain ⟨_, _, _, _, _, post⟩ := LinkLayerNdWire.nd_ready_len_spec s_ _ own
    obtain rfl := Library.ok_inj (post.len_run.symm.trans length)
    exact ⟨Nat.le_trans post.len_le (by decide), rfl⟩
  | due _ _ _ _ _ _ _ tail => obtain ⟨len, least⟩ := request_length tail; exact ⟨by omega, least⟩
  | idle _ _ _ _ tail => obtain ⟨len, least⟩ := request_length tail; exact ⟨by omega, least⟩

/-- **What the link puts around a unit of the layer above**: 14 octets and a least length of 60 on
Ethernet, nothing on a bare IP device. -/
theorem header_length {s s_ : lm.State} {request : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (ran : lm.layer.header s request = ok (.Now hd, s_)) :
    s.medium = .Ethernet ∧ hd.len.val = 14 ∧ hd.least.val = 60 ∨
      s.medium = .Ip ∧ hd.len.val = 0 ∧ hd.least.val = 0 := by
  have around : resolvedHeader.len.val = 14 ∧ resolvedHeader.least.val = 60 := by
    simp [resolvedHeader, LinkEffect.header_eq, LinkEffect.min_frame_eq]
  cases (header_effect lm.mem s request (.Now hd)).mp (header_answer_of_ok lm.mem s s_ request _ ran) with
  | bare _ _ ip => exact .inr ⟨ip, rfl, rfl⟩
  | v4 _ ethernet _ send => cases send; exact .inl ⟨ethernet, around⟩
  | v6 _ _ ethernet _ send => cases send; exact .inl ⟨ethernet, around⟩

/-- **A frame of more than 310 octets holds a unit of more than 296.** The join of the layers asks the
device for the larger of the header with the unit and the least length. -/
theorem long_frame_long_unit {s s_ : lm.State} {request : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (ran : lm.layer.header s request = ok (.Now hd, s_)) {unit : Nat}
    (long : 310 < max (hd.len.val + unit) hd.least.val) : 296 < unit := by
  rcases header_length ran with ⟨-, len, least⟩ | ⟨-, len, least⟩ <;> omega

/-- Ethernet adds 14 octets to two lengths and pads the result to at least 60 octets. -/
theorem ethernet_frame_length {header unit ahead total : Usize}
    (headers : HEADER + header = ok ahead) (size : ahead + unit = ok total) :
    (if total < MIN_FRAME then MIN_FRAME else total).val = max (14 + header.val + unit.val) 60 := by
  rw [LinkEffect.header_eq] at headers
  have first := UScalar.add_equiv 14#usize header
  have whole := UScalar.add_equiv ahead unit
  rw [headers] at first
  rw [size] at whole
  have first := first.2.1
  have whole := whole.2.1
  rw [LinkEffect.min_frame_eq]
  split <;> scalar_tac

end LinkLayerTop
