import LinkLayer.Effect.DestinationForSend
import LinkLayer.Effect.Medium
import FictionetLayerLink.Groups.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wrap

/-! # The layer's `wrap`

On a bare IP medium `wrap` writes nothing. On Ethernet it is `Link::wrap_resolved` with the destination
`Link::destination_for_send` answers. Where that answers none it writes nothing. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

theorem wrap_bare {s : Link M A N O N6 R6 D6 Ow OU} (medium : s.medium = .Ip) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out = ok (s, out) := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp only [medium, bind_ok, uncurry_apply_pair, ↓reduceIte, medium_same medium]

/-- With the destination known, `wrap` is `wrap_resolved` to it. -/
theorem wrap_to_destination {s next : Link M A N O N6 R6 D6 Ow OU} (medium : s.medium = .Ethernet)
    {request : fictionet_interface_packets.Frame U32} {mac : Std.Array U8 6#usize}
    (chosen : Link.destination_for_send mem s request.next_hop = ok (some mac, next)) (now : U64) (out : Slice U8) :
    Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out =
      Link.wrap_resolved mem next now request mac out := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  simp only [medium, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, medium_same medium, chosen]

/-- What a `wrap` that returns did. -/
inductive WrapRun (s : Link M A N O N6 R6 D6 Ow OU) (now : U64) (request : fictionet_interface_packets.Frame U32)
    (out : Slice U8) : Link M A N O N6 R6 D6 Ow OU → Slice U8 → Prop
  | bare (medium : s.medium = .Ip) : WrapRun s now request out s out
  | unknown {next : Link M A N O N6 R6 D6 Ow OU} (medium : s.medium = .Ethernet)
      (asked : Link.destination_for_send mem s request.next_hop = ok (none, next)) : WrapRun s now request out next out
  | resolved {mac : Std.Array U8 6#usize} {next s' : Link M A N O N6 R6 D6 Ow OU} {out' : Slice U8}
      (medium : s.medium = .Ethernet)
      (asked : Link.destination_for_send mem s request.next_hop = ok (some mac, next))
      (wrote : Link.wrap_resolved mem next now request mac out = ok (s', out')) : WrapRun s now request out s' out'

theorem wrap_to_run {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {request : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (ran : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap mem s now request out = ok (s', out')) :
    WrapRun mem s now request out s' out' := by
  cases medium : s.medium with
  | Ip =>
    rw [wrap_bare mem medium] at ran
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
    exact .bare medium
  | Ethernet =>
    unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at ran
    simp only [medium, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, medium_same medium] at ran
    obtain ⟨⟨found, next⟩, asked, ran⟩ := Library.bind_ok_inv ran
    simp only [uncurry_apply_pair] at ran
    cases found with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
      exact .unknown medium asked
    | some _ => exact .resolved medium asked ran

end LinkEffect
