import FictionetRouter.Groups.message_answer_echo
import Ipv4Write
import Ipv6Write
import IcmpChecksum
import RouterProofs.Effect.Options.Quad
import RouterProofs.Effect.Message.Small

/-! # Turning an Echo Request into an Echo Reply in place

`message.answer_echo` terminates and preserves `p.length` whenever:
- for IPv4 `me`: `22 ≤ p.length` (satisfied by every echo request, which has `28 ≤ p.length`);
- for IPv6 `me`: either `p` is not a valid IPv6 fixed header, or `42 ≤ p.length`
  (satisfied by every IPv6 echo request, which has `48 ≤ p.length`). -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Message

theorem answer_echo_spec (p : Slice U8) (me : fictionet_core.addresses.Address)
    (identification : U16)
    (h4 : (∃ a, me = .V4 a) → 22 ≤ p.length)
    (h6 : (∃ a, me = .V6 a) → 40 ≤ p.length → 42 ≤ p.length) :
    message.answer_echo p me identification ⦃ p' => p'.length = p.length ⦄ := by
  unfold message.answer_echo
  cases me with
  | V4 me1 =>
    have hp22 : 22 ≤ p.length := h4 ⟨me1, rfl⟩
    have hh4 : (fictionet_proto_ip.ipv4.HEADER_MIN : Usize).val = 20 := by
      rw [ProtoIp.ipv4_HEADER_MIN_eq]; rfl
    step as ⟨_, _⟩
    simp only [lift, bind_ok]
    step with RouterProofs.Effect.Options.quad_spec p 12#usize (by scalar_tac) as ⟨a, _⟩
    step with Ipv4Write.ipv4_header_write p _ as ⟨okFlag, p1, hp1⟩
    have hp1_len : p1.length = p.length := by
      cases okFlag with
      | true => exact hp1.2.2.1
      | false => rw [hp1.1]
    step as ⟨msg, back, _, hmsgl, hback⟩
    have hmsg2 : 2 ≤ msg.length := by omega
    step as ⟨msg1, hmsg1⟩
    have hmsg1_len : msg1.length = msg.length := by
      show msg1.val.length = msg.val.length; rw [hmsg1, Slice.set_val_eq, List.length_set]
    step as ⟨msg2, hmsg2⟩
    step with IcmpChecksum.icmp4_seal msg2 as ⟨_, msg3, hmsg3_len, _, _⟩
    show (back msg3).val.length = p.val.length
    rw [hback]; simp [List.length_setSlice!, Slice.length, hp1_len]
  | V6 me1 =>
    have hh6 : (fictionet_proto_ip.ipv6.HEADER : Usize).val = 40 := by
      rw [ProtoIp.ipv6_HEADER_eq]; rfl
    let cfg : FictionetSpec.Ip.Ipv6Config := ⟨fun _ => false, fun _ => false, fun _ => 0⟩
    step with Ipv6Write.ipv6_fixed_read cfg p as ⟨o, ho⟩
    cases o with
    | none => simp [WP.spec_ok]
    | some h =>
      have hp40 : 40 ≤ p.length := by
        have := ho.1; simpa [Slice.length] using this
      have hp42 : 42 ≤ p.length := h6 ⟨me1, rfl⟩ hp40
      simp only [lift, bind_ok]
      step as ⟨_, _⟩
      step as ⟨_, _⟩
      step as ⟨_, _⟩
      step as ⟨_, _⟩
      step with outgoing_spec (core.num.U128.from_be_bytes me1) h.source message.HOPS as ⟨o1, _⟩
      step with Ipv6Write.ipv6_header_write cfg p _ as ⟨okFlag, p1, hp1⟩
      have hp1_len : p1.length = p.length := by
        cases okFlag with
        | true => exact hp1.2.2.2.1
        | false => rw [hp1.1]
      step as ⟨msg, back, _, hmsgl, hback⟩
      have hmsg2 : 2 ≤ msg.length := by omega
      step as ⟨msg1, hmsg1⟩
      have hmsg1_len : msg1.length = msg.length := by
        show msg1.val.length = msg.val.length; rw [hmsg1, Slice.set_val_eq, List.length_set]
      step as ⟨msg2, hmsg2⟩
      step with IcmpChecksum.icmp6_seal (core.num.U128.from_be_bytes me1) h.source msg2
        as ⟨_, msg3, hmsg3_len, _, _⟩
      show (back msg3).val.length = p.val.length
      rw [hback]; simp [List.length_setSlice!, Slice.length, hp1_len]

end RouterProofs.Effect.Message
