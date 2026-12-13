import LinkLayer.Effect.Arrive

/-! # Link ingress returns without a held payload -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

private theorem bind_ne_ok_of {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : ∀ a, f a ≠ ok y) : (m >>= f) ≠ ok y := by
  cases m with
  | ret a => simpa only [Std.bind_tc_ok, Std.bind_ok] using h a
  | vis _ _ => simp [Std.bind_tc_vis]
  | div => simp [Std.bind_tc_div]

private theorem arrive_ip_ne_held (octets : Slice U8) (ipv6_disabled : Bool) :
    fictionet_layer_link.arrive_ip octets ipv6_disabled ≠ ok .Held := by
  unfold fictionet_layer_link.arrive_ip
  apply bind_ne_ok_of; intro b
  split
  · simp
  · apply bind_ne_ok_of; intro i
    apply bind_ne_ok_of; intro i1
    split
    · apply bind_ne_ok_of; intro o
      cases o <;> simp
    · cases ipv6_disabled with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply bind_ne_ok_of; intro o
        cases o <;> simp
    · simp

private theorem link_client_ne_held {M A N O N6 R6 D6 Ow OU : Type}
    (mem : fictionet_layer_link.memory.Memory M A N O N6 R6 D6 Ow OU)
    (self : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU)
    (src : Std.Array U8 6#usize) (kind : U16)
    (cast : fictionet_interface_packets.LinkCast) (data : Slice U8)
    (t' : fictionet_layer_link.Link M A N O N6 R6 D6 Ow OU) :
    fictionet_layer_link.Link.client mem self src kind cast data ≠ ok (.Held, t') := by
  unfold fictionet_layer_link.Link.client
  apply bind_ne_ok_of; intro b
  split
  · simp
  · apply bind_ne_ok_of; intro o
    cases o with
    | none =>
      by_cases hkind : kind = fictionet_layer_link.ARP
      · simp only [hkind, ↓reduceIte]
        apply bind_ne_ok_of; intro s1; simp
      · simp only [hkind, ↓reduceIte]; simp
    | some inp =>
      by_cases hkind : kind = fictionet_layer_link.IPV6
      · simp only [hkind, ↓reduceIte]
        apply bind_ne_ok_of; intro bdis
        cases bdis with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply bind_ne_ok_of; intro p
          rcases p with ⟨b1, s1⟩
          cases b1 <;> simp
      · simp only [hkind, ↓reduceIte]; simp

/-- A successful Link arrival can consume or forward the input immediately.
It never leaves a payload for the caller to read through the held entry. -/
theorem arrive_ne_held {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (self next : Link M A N O N6 R6 D6 Ow OU)
    (now : U64) (wire : fictionet_interface_frames.Wire (Slice U8)) :
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      mem self now wire ≠ ok (.Held, next) := by
  intro held
  have run := arrive_to_run mem self now wire (.Held, next) held
  cases run with
  | ip _ _ _ packet => exact arrive_ip_ne_held _ _ packet
  | short _ _ _ _ _ _ read =>
    rcases arrive_short_client_or_drop read with rejected | ⟨src, kind, cast, bytes, passed⟩
    · cases rejected
    · exact link_client_ne_held _ _ src kind cast bytes _ passed
  | eth _ _ _ _ _ _ admitted =>
    rename_i ethRun
    cases ethRun with
    | client _ _ _ _ _ _ _ handoff => exact link_client_ne_held _ _ _ _ _ _ _ handoff

end LinkEffect

#print axioms LinkEffect.arrive_ne_held
