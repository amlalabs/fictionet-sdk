import FictionetRouter.Groups.message_HOPS
import Ipv6Write
import RouterProofs.Effect.Message.Small
import RouterProofs.Effect.Message.IcmpEncode6

/-! # Writing an ICMPv6 error message with its IPv6 header

`message.write6` terminates and preserves `out.length` whenever
`48 ≤ out.length` and `out.length - 48 ≤ octets.length`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Message

theorem write6_spec (octets : Slice U8) (report : message.Report)
    (src dst : U128) (out : Slice U8)
    (h48 : 48 ≤ out.length) (hquote : out.length - 48 ≤ octets.length) :
    message.write6 octets report src dst out ⦃ r => r.2.length = out.length ⦄ := by
  have hh : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have he : (message.ERROR : Usize).val = 8 := by unfold message.ERROR; rfl
  unfold message.write6
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨quote, _⟩
  step as ⟨body, back, _, _, hback⟩
  step with message6_spec report as ⟨m⟩
  step with icmp_encode_v6_spec src dst m quote body as ⟨r, body1, _⟩
  cases r with
  | Err _ =>
    simp only [WP.spec_ok]
    show (back body1).val.length = out.val.length
    rw [hback]; simp [List.length_setSlice!]
  | Ok _ =>
    have hlen1 : (back body1).length = out.length := by
      show (back body1).val.length = out.val.length
      rw [hback]; simp [List.length_setSlice!]
    step with outgoing_spec src dst message.HOPS as ⟨o, _⟩
    let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    apply WP.spec_mono (Ipv6Write.ipv6_header_write cfg (back body1) o)
    rintro ⟨okFlag, out2⟩ hout2
    cases okFlag with
    | true => exact hout2.2.2.2.1.trans hlen1
    | false => exact (congrArg Slice.length hout2.1).trans hlen1

end RouterProofs.Effect.Message
