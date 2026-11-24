import IcmpMessage
import IpIcmpExtRecvWitnesses

/-! # The ICMP decoder accepts errors that carry an RFC 4884 extension

`icmp::read_v4` and `icmp::read_v6` on the two Time Exceeded messages of
`IpIcmpExtRecvWitnesses` (a length attribute, the original datagram padded to
128 octets, an extension structure, and a checksum over all of it): each
decoder accepts the message as a Time Exceeded with code 0. With the spec
witnesses, its quote starts with the original datagram, whose protocol is
UDP. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.IcmpExtRecv

set_option autoImplicit false

namespace IcmpExtRecv

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m with
  | ok v => exact ⟨v, rfl, h⟩
  | fail e => cases h
  | div => cases h

/-- RFC 792, RFC 1122 3.2.2.4 and RFC 4884 5: `icmp::read_v4` on the octets of
an ICMPv4 Time Exceeded carrying an extension structure (`timeExceeded4`)
accepts it as a Time Exceeded with code 0. -/
theorem read_v4_time_exceeded_ext (bytes : Slice U8) (hb : (wire bytes.val) = timeExceeded4) :
    ∃ h c, icmp.read_v4 bytes = ok (.Ok h) ∧ h.message = .V4TimeExceeded c ∧ c.val = 0 := by
  obtain ⟨r, hr, hno, hacc, hm⟩ := ok_of_spec (IcmpMessage.icmp4_message_decode bytes)
  rw [hb] at hacc hm
  obtain ⟨h, rfl⟩ := hacc timeExceeded4_accepted
  obtain ⟨-, hmean⟩ := hm
  rw [timeExceeded4_meaning] at hmean
  refine ⟨h, ?_⟩
  cases hmsg : h.message
  all_goals first | (rw [hmsg] at hmean; simp at hmean; done) | skip
  case V4TimeExceeded c =>
    rw [hmsg] at hmean
    refine ⟨c, hr, rfl, ?_⟩
    have hk := congrArg (fun o : Option Icmp4Message => match o with
      | some (.timeExceeded k _) => k.toNat
      | _ => 1) hmean
    simp at hk
    have hlt : c.val < 2 ^ 8 := c.hBounds
    omega

/-- RFC 4443 2.3, 3.3 and RFC 4884 5: `icmp::read_v6`, from 2001:db8::ff to
2001:db8::1, on the octets of an ICMPv6 Time Exceeded carrying an extension
structure (`timeExceeded6`) accepts it as a Time Exceeded with code 0. -/
theorem read_v6_time_exceeded_ext (source destination : U128) (bytes : Slice U8)
    (hs : source.bv = router6) (hd : destination.bv = host6)
    (hb : (wire bytes.val) = timeExceeded6) :
    ∃ h c, icmp.read_v6 source destination bytes = ok (.Ok h) ∧
      h.message = .V6TimeExceeded c ∧ c.val = 0 := by
  obtain ⟨r, hr, hno, hacc, hm⟩ := ok_of_spec (IcmpMessage.icmp6_message_decode source destination bytes)
  rw [hb, hs, hd] at hacc
  rw [hb] at hm
  obtain ⟨h, rfl⟩ := hacc timeExceeded6_accepted
  obtain ⟨-, hmean⟩ := hm
  rw [timeExceeded6_meaning] at hmean
  refine ⟨h, ?_⟩
  cases hmsg : h.message
  all_goals first | (rw [hmsg] at hmean; simp at hmean; done) | skip
  case V6TimeExceeded c =>
    rw [hmsg] at hmean
    refine ⟨c, hr, rfl, ?_⟩
    have hk := congrArg (fun o : Option Icmp6Message => match o with
      | some (.timeExceeded k _) => k.toNat
      | _ => 1) hmean
    simp at hk
    have hlt : c.val < 2 ^ 8 := c.hBounds
    omega

end IcmpExtRecv
