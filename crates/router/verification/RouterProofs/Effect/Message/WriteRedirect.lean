import FictionetRouter.Groups.message_REDIRECT
import Ipv6Write
import LinkRfc
import RouterProofs.Effect.Message.Small
import RouterProofs.Effect.Message.NdpEmit

/-! # Writing an IPv6 Neighbor Discovery Redirect message

`message.write_redirect` terminates and preserves `out.length` whenever
`out.length` lies in `[88 + link, 1280]` and `out.length - (88 + link) ≤ octets.length`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Message

theorem write_redirect_spec (octets : Slice U8) (better : message.Neighbor)
    (src dst : U128) (out : Slice U8)
    (hmin : (if better.hardware.isSome then 96 else 88) ≤ out.length)
    (hmax : out.length ≤ 1280)
    (hquote : out.length - (if better.hardware.isSome then 96 else 88) ≤ octets.length) :
    message.write_redirect octets better src dst out ⦃ r => r.2.length = out.length ⦄ := by
  have hh : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
    unfold fictionet_proto_ip.ipv6.HEADER; rfl
  have hr : (message.REDIRECT : Usize).val = 40 := by unfold message.REDIRECT; rfl
  have ho : (message.OPTION : Usize).val = 8 := by unfold message.OPTION; rfl
  unfold message.write_redirect
  cases haddr : better.address with
  | V4 _ => simp [WP.spec_ok]
  | V6 target =>
    let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    step with Ipv6Write.ipv6_fixed_read cfg octets as ⟨o, _⟩
    cases o with
    | none => simp [WP.spec_ok]
    | some about =>
      simp only [lift, bind_ok]
      have hlen_out : (Slice.len out).val = out.length := Slice.len_val out
      have h88 : 88 ≤ out.length := by
        cases hhw : better.hardware with
        | none => simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hmin; omega
        | some _ => simp only [hhw, Option.isSome_some, ↓reduceIte] at hmin; omega
      step as ⟨i2, hi2⟩
      step as ⟨len, hlen⟩
      have hlen_le : len.val ≤ 1200 := by omega
      apply WP.spec_bind (Pₘ := fun p => p.2.val = if better.hardware.isSome then 8 else 0)
      · cases better.hardware with
        | none => simp [WP.spec_ok]
        | some hardware =>
          step as ⟨o2, _⟩
          step as ⟨o3, _⟩
          step as ⟨s, _, _, hsl, _⟩
          step with core.slice.Slice.copy_from_slice.step_spec _ s (Array.to_slice hardware)
            (by rw [hsl, Array.length_to_slice]; scalar_tac) as ⟨_, _⟩
          simp [ho]
      · rintro ⟨options1, atPos⟩ hatPos
        simp only [Std.uncurry_apply_pair]
        have hlen_ge : atPos.val + 8 ≤ len.val := by
          cases hhw : better.hardware with
          | none =>
            simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hmin hatPos; omega
          | some _ =>
            simp only [hhw, Option.isSome_some, ↓reduceIte] at hmin hatPos; omega
        have hq_le : len.val - atPos.val - 8 ≤ octets.length := by
          cases hhw : better.hardware with
          | none =>
            simp only [hhw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hquote hatPos; omega
          | some _ =>
            simp only [hhw, Option.isSome_some, ↓reduceIte] at hquote hatPos; omega
        step as ⟨options2, _⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, _⟩
        step as ⟨i5, hi5⟩
        step as ⟨options3, _⟩
        step as ⟨i7, hi7⟩
        step as ⟨s, _, _, hsl, _⟩
        step as ⟨i8, hi8⟩
        step as ⟨s1, _, hs1_len⟩
        step with core.slice.Slice.copy_from_slice.step_spec _ s s1
          (by rw [hsl, hs1_len]; omega) as ⟨_, _⟩
        step as ⟨s3, _⟩
        let env : fictionet_proto_link.ndp.Envelope := {
          source := src,
          destination := dst,
          hop_limit := fictionet_proto_link.ndp.HOP_LIMIT,
          extension_length := 0#usize,
          security_overhead := 0#usize,
          checksum_destination := none
        }
        let ipFields : Link.Nd.IpFields := {
          src := Link.Nd.ip6At ((Wire.beBytes 16 env.source.val).map Link.ofWire) 0,
          dst := Link.Nd.ip6At ((Wire.beBytes 16 env.destination.val).map Link.ofWire) 0,
          hopLimit := env.hop_limit.val,
          extensionHeaders := [],
          checksumDestination := none
        }
        obtain ⟨r, hr, _⟩ := LinkRfc.nd_put_message_rfc env
          (.Redirect (core.num.U128.from_be_bytes target) about.destination) s3
          ipFields rfl rfl rfl rfl rfl
        rw [hr, bind_ok]
        cases r with
        | Err _ => simp [WP.spec_ok]
        | Ok pm =>
          step as ⟨s4, back1, _, _, hback1⟩
          step with ndp_put_message_emit_spec pm s4 as ⟨_, _, s5, _⟩
          have hlen1 : (back1 s5).length = out.length := by
            show (back1 s5).val.length = out.val.length
            rw [hback1]; simp [List.length_setSlice!]
          step with outgoing_spec src dst fictionet_proto_link.ndp.HOP_LIMIT as ⟨o1, _⟩
          apply WP.spec_mono (Ipv6Write.ipv6_header_write cfg (back1 s5) o1)
          rintro ⟨okFlag, out2⟩ hout2
          cases okFlag with
          | true => exact hout2.2.2.2.1.trans hlen1
          | false => exact (congrArg Slice.length hout2.1).trans hlen1

end RouterProofs.Effect.Message
