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

private theorem request_length {now : U64} {s s_ : ArrayLink}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (tail : PrepareArp Mem now s (some hd) s_) :
    hd.len.val = 60 ∧ hd.least.val = 0 := by
  cases tail with
  | request _ ran =>
    cases (request_header_effect Mem s (some hd) s_).mp ran with
    | scanned _ _ scan =>
      obtain ⟨-, rfl, -⟩ := scan.ready_of_some
      exact ⟨by simp [LinkEffect.min_frame_eq], rfl⟩

/-- **A frame of the link's own has at most 102 octets**, whatever the link has to send. -/
theorem prepare_length {places : Usize} {defers : Prop} {s s_ : ArrayLink} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device} (called : LinkCalled places defers s)
    (ran : linkLayer.prepare s now = ok (some hd, s_)) : hd.len.val ≤ 102 ∧ hd.least.val = 0 := by
  have own := (called.prepare ran).ready.1.own_len
  cases (prepare_effect Mem s now (some hd) s_).mp ran with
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
theorem header_length {s s_ : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (ran : linkLayer.header s request = ok (.Now hd, s_)) :
    s.medium = .Ethernet ∧ hd.len.val = 14 ∧ hd.least.val = 60 ∨
      s.medium = .Ip ∧ hd.len.val = 0 ∧ hd.least.val = 0 := by
  have around : resolvedHeader.len.val = 14 ∧ resolvedHeader.least.val = 60 := by
    simp [resolvedHeader, LinkEffect.header_eq, LinkEffect.min_frame_eq]
  cases (header_effect Mem s request (.Now hd)).mp (header_answer_of_ok Mem s s_ request _ ran) with
  | bare _ _ ip => exact .inr ⟨ip, rfl, rfl⟩
  | v4 _ ethernet _ send => cases send; exact .inl ⟨ethernet, around⟩
  | v6 _ _ ethernet _ send => cases send; exact .inl ⟨ethernet, around⟩

/-- **A frame of more than 310 octets holds a unit of more than 296.** The join of the layers asks the
device for the larger of the header with the unit and the least length. -/
theorem long_frame_long_unit {s s_ : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    (ran : linkLayer.header s request = ok (.Now hd, s_)) {unit : Nat}
    (long : 310 < max (hd.len.val + unit) hd.least.val) : 296 < unit := by
  rcases header_length ran with ⟨-, len, least⟩ | ⟨-, len, least⟩ <;> omega

/-- **`send_to` returning `Now` on Ethernet is `header` returning `Now` (14 octets, least 60).** -/
theorem header_of_send_to_now {s s_ : ArrayLink} {request : fictionet_interface_packets.Frame U32}
    {mac : Std.Array U8 6#usize} (ethernet : s.medium = .Ethernet)
    (ran : Link.send_to Mem s request = ok (.Now mac, s_)) :
    ∃ hd, linkLayer.header s request = ok (.Now hd, s_) ∧ hd.len.val = 14 ∧ hd.least.val = 60 := by
  have prepared := ethernet_send_to_prepared ethernet ran
  have headed := (send_to_header_now Mem s s_ request _ _ mac prepared).2
  rcases header_length headed with ⟨-, len, least⟩ | ⟨ip, -⟩
  · exact ⟨_, headed, len, least⟩
  · rw [ethernet] at ip; cases ip

end LinkLayerTop
