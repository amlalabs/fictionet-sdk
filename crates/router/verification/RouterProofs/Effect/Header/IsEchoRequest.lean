import FictionetRouter.Groups.header_is_echo_request
import IcmpMessage
import RouterProofs.Effect.Header.ValidSeen

/-! # Recognizing ICMPv4 and ICMPv6 Echo Requests

`header.is_echo_request` terminates on every `ValidSeen` header, and when it
returns `true` the packet holds at least 28 octets (IPv4) or 48 octets (IPv6),
ensuring `message.answer_echo` has room for both the IP header and the 8-octet
ICMP echo header. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

private theorem icmp4Meaning_echo_len {m : FictionetSpec.Ip.Bytes} {c id sq rest}
    (h : FictionetSpec.Ip.icmp4Meaning m = some (.echo c id sq rest)) :
    8 ≤ m.length := by
  unfold FictionetSpec.Ip.icmp4Meaning at h
  dsimp only at h
  by_cases hlen : m.length < FictionetSpec.Ip.icmp4MinLength (FictionetSpec.Ip.icmpType m)
  · rw [ite_eq_left hlen] at h; cases h
  · rw [ite_eq_right hlen] at h
    by_cases h0 : FictionetSpec.Ip.icmpType m = 0
    · rw [ite_eq_left h0] at h; cases h
    rw [ite_eq_right h0] at h
    by_cases h8 : FictionetSpec.Ip.icmpType m = 8
    · rw [h8] at hlen
      have hmin8 : FictionetSpec.Ip.icmp4MinLength 8 = 8 := by decide
      omega
    rw [ite_eq_right h8] at h
    by_cases h3 : FictionetSpec.Ip.icmpType m = 3
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : FictionetSpec.Ip.icmpType m = 4
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    by_cases h5 : FictionetSpec.Ip.icmpType m = 5
    · rw [ite_eq_left h5] at h; cases h
    rw [ite_eq_right h5] at h
    by_cases h11 : FictionetSpec.Ip.icmpType m = 11
    · rw [ite_eq_left h11] at h; cases h
    rw [ite_eq_right h11] at h
    by_cases h12 : FictionetSpec.Ip.icmpType m = 12
    · rw [ite_eq_left h12] at h; cases h
    rw [ite_eq_right h12] at h
    by_cases h13 : FictionetSpec.Ip.icmpType m = 13
    · rw [ite_eq_left h13] at h; cases h
    rw [ite_eq_right h13] at h
    by_cases h14 : FictionetSpec.Ip.icmpType m = 14
    · rw [ite_eq_left h14] at h; cases h
    rw [ite_eq_right h14] at h
    by_cases h15 : FictionetSpec.Ip.icmpType m = 15
    · rw [ite_eq_left h15] at h; cases h
    rw [ite_eq_right h15] at h
    by_cases h16 : FictionetSpec.Ip.icmpType m = 16
    · rw [ite_eq_left h16] at h; cases h
    rw [ite_eq_right h16] at h
    cases h

private theorem icmp6Meaning_echo_len {m : FictionetSpec.Ip.Bytes} {c id sq rest}
    (h : FictionetSpec.Ip.icmp6Meaning m = some (.echoRequest c id sq rest)) :
    8 ≤ m.length := by
  unfold FictionetSpec.Ip.icmp6Meaning at h
  dsimp only at h
  by_cases hlen : m.length < (if FictionetSpec.Ip.icmp6IsKnown (FictionetSpec.Ip.icmpType m) then 8 else 4)
  · rw [ite_eq_left hlen] at h; cases h
  · rw [ite_eq_right hlen] at h
    by_cases h1 : FictionetSpec.Ip.icmpType m = 1
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h2 : FictionetSpec.Ip.icmpType m = 2
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : FictionetSpec.Ip.icmpType m = 3
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : FictionetSpec.Ip.icmpType m = 4
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    by_cases h128 : FictionetSpec.Ip.icmpType m = 128
    · rw [h128] at hlen
      have hk : FictionetSpec.Ip.icmp6IsKnown 128 = true := by decide
      rw [ite_eq_left hk] at hlen
      omega
    rw [ite_eq_right h128] at h
    by_cases h129 : FictionetSpec.Ip.icmpType m = 129
    · rw [ite_eq_left h129] at h; cases h
    rw [ite_eq_right h129] at h
    by_cases hlt : FictionetSpec.Ip.icmpType m < 128
    · rw [ite_eq_left hlt] at h; cases h
    rw [ite_eq_right hlt] at h
    cases h

theorem is_echo_request_spec (seen : header.Seen) (hvalid : ValidSeen seen) :
    header.is_echo_request seen ⦃ b =>
      b = true →
        ((∃ a, seen.source = .V4 a) → 28 ≤ seen.octets.length) ∧
        ((∃ a, seen.source = .V6 a) → 48 ≤ seen.octets.length) ⦄ := by
  unfold header.is_echo_request
  cases hsrc : seen.source with
  | V4 a =>
    rcases hvalid with ⟨_, _, _, _, h20, _⟩ | ⟨_, _, hs6, _⟩
    · step as ⟨_, _⟩
      simp only [lift, bind_ok]
      step as ⟨_, _⟩
      step as ⟨proto, _⟩
      cases hplain : seen.is_plain with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]; intro h; cases h
      | true =>
        simp only [↓reduceIte]
        have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
          unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
        split
        · split
          · step as ⟨s, hs⟩
            have hsl : s.length = seen.octets.length - 20 := by
              show s.val.length = _
              rw [hs]; simp [List.length_drop, hh4]
            step with IcmpMessage.icmp4_message_decode s as ⟨r, _, _, hr⟩
            cases r with
            | Err _ =>
              simp only [WP.spec_ok]; intro h; cases h
            | Ok hdr =>
              dsimp only at hr ⊢
              cases hm : hdr.message <;> (dsimp only; simp only [WP.spec_ok])
              all_goals try (intro h; exact Bool.noConfusion h)
              intro _
              refine ⟨fun _ => ?_, fun _ hc => by cases hc⟩
              rw [hm] at hr
              dsimp only at hr
              have hlen8 := icmp4Meaning_echo_len hr.2
              have : 8 ≤ s.length := by show 8 ≤ s.val.length; simpa using hlen8
              omega
          · simp only [WP.spec_ok]; intro h; cases h
        · simp only [WP.spec_ok]; intro h; cases h
    · rw [hsrc] at hs6; cases hs6
  | V6 a =>
    cases hdst : seen.destination with
    | V4 _ =>
      simp only [WP.spec_ok]; intro h; cases h
    | V6 b =>
      rcases hvalid with ⟨_, _, hs4, _⟩ | ⟨_, _, _, _, h40, _⟩
      · rw [hsrc] at hs4; cases hs4
      · simp only [lift, bind_ok]
        step as ⟨nh, _⟩
        have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
          unfold fictionet_proto_ip.ipv6.HEADER; rfl
        split
        · step as ⟨s, hs⟩
          have hsl : s.length = seen.octets.length - 40 := by
            show s.val.length = _
            rw [hs]; simp [List.length_drop, hh6]
          step with IcmpMessage.icmp6_message_decode
            (core.num.U128.from_be_bytes a) (core.num.U128.from_be_bytes b) s
            as ⟨r, _, _, hr⟩
          cases r with
          | Err _ =>
            simp only [WP.spec_ok]; intro h; cases h
          | Ok hdr =>
            dsimp only at hr ⊢
            cases hm : hdr.message <;> (dsimp only; simp only [WP.spec_ok])
            all_goals try (intro h; exact Bool.noConfusion h)
            intro _
            refine ⟨(fun _ hc => by cases hc), fun _ => ?_⟩
            rw [hm] at hr
            dsimp only at hr
            have hlen8 := icmp6Meaning_echo_len hr.2
            have : 8 ≤ s.length := by show 8 ≤ s.val.length; simpa using hlen8
            omega
        · simp only [WP.spec_ok]; intro h; cases h

end RouterProofs.Effect.Header
