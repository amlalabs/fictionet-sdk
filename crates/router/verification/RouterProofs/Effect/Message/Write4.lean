import FictionetRouter.Groups.message_write4
import Ipv4Write
import RouterProofs.Effect.Message.Small
import RouterProofs.Effect.Message.IcmpEncode4

/-! # Writing an ICMPv4 error message with its IPv4 header

`message.write4` terminates and preserves `out.length` whenever `2 ≤ octets.length`,
`28 ≤ out.length`, and `out.length - 28 ≤ octets.length`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Message

theorem write4_spec (octets : Slice U8) (report : message.Report)
    (ends : U32 × U32) (identification : U16) (out : Slice U8)
    (hoct : 2 ≤ octets.length) (h28 : 28 ≤ out.length)
    (hquote : out.length - 28 ≤ octets.length) :
    message.write4 octets report ends identification out ⦃ r => r.2.length = out.length ⦄ := by
  have hh : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  rcases ends with ⟨source, destination⟩
  unfold message.write4
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨quote, _⟩
  step as ⟨body, back, _, _, hback⟩
  step with message4_spec report as ⟨m⟩
  step with icmp_encode_v4_spec m quote body as ⟨r, body1, _⟩
  cases r with
  | Err _ =>
    simp only [WP.spec_ok]
    show (back body1).val.length = out.val.length
    rw [hback]; simp [List.length_setSlice!]
  | Ok _ =>
    have hlen1 : (back body1).length = out.length := by
      show (back body1).val.length = out.val.length
      rw [hback]; simp [List.length_setSlice!]
    step as ⟨_, _⟩
    simp only [lift, bind_ok]
    apply WP.spec_mono (Ipv4Write.ipv4_header_write (back body1) _)
    rintro ⟨okFlag, out2⟩ hout2
    cases okFlag with
    | true => exact hout2.2.2.1.trans hlen1
    | false => exact (congrArg Slice.length hout2.1).trans hlen1

end RouterProofs.Effect.Message
