import IpLayer.Effect.Host.Room
import IpLayer.Lemmas.V6.Icmp.V6MessageOf

/-! # Whether an ICMPv6 message is an Echo Request (`v6.asks_echo`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerV6

/-- It answers yes exactly for a message of type 128 with no error in it. -/
theorem v6_asks_echo_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    ∃ asks, v6.asks_echo h at_ d = ok asks ∧
      (asks = true ↔ byteAt (wire d.val) at_.val = 128 ∧
        ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire d.val))) (addr6 (destination6 (wire d.val)))
          (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) e) := by
  obtain ⟨message, run, read⟩ := v6_message_of_spec h at_ d h40 hle hend hsrc hdst hlim
  unfold v6.asks_echo
  by_cases inside : at_ < Slice.len d
  swap
  · refine ⟨false, by simp only [inside, ↓reduceIte], by simp, fun ⟨kind, _⟩ => ?_⟩
    rw [byteAt_wire_ge _ _ (by have : ¬ at_.val < d.length := inside; simp only [Slice.length] at this; omega)] at kind
    omega
  have within : at_.val < d.length := inside
  obtain ⟨octet, get, value⟩ := ok_of_spec (Slice.index_usize_spec d at_ within)
  have type : byteAt (wire d.val) at_.val = octet.val := by rw [byteAt_wire d.val at_.val within, value]
  by_cases kind : octet = 128#u8
  swap
  · refine ⟨false, by simp only [inside, ↓reduceIte, get, bind_ok, kind], by simp, fun ⟨is, _⟩ => ?_⟩
    exact (kind (UScalar.eq_of_val_eq (type.symm.trans is))).elim
  have is : byteAt (wire d.val) at_.val = 128 := by rw [type, kind]; rfl
  cases message with
  | none =>
    refine ⟨false, by simp only [inside, ↓reduceIte, get, bind_ok, kind, run], by simp, fun ⟨_, whole⟩ => ?_⟩
    obtain ⟨e, wrong⟩ := read
    exact (whole e wrong).elim
  | some message =>
    obtain ⟨whole, _, meaning⟩ := read
    have cut : ¬ (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length <
        (if icmp6IsKnown (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) then 8 else 4) := whole .truncated
    have echo : icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) = 128 := by
      have some_ : 0 < (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length := by split at cut <;> omega
      rw [← is]
      unfold icmpType byteAt slice at *
      simp only [List.length_take] at some_
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_zero]
    rw [echo] at cut
    unfold icmp6Meaning at meaning
    simp only [echo, cut, ↓reduceIte] at meaning
    cases message with
    | V6EchoRequest => exact ⟨true, by simp only [inside, ↓reduceIte, get, bind_ok, kind, run], by simp [is, whole]⟩
    | V6Unknown => exfalso; revert meaning; simp; split <;> simp
    | _ => simp at meaning

/-- A message of type 128 with no error in it asks. -/
theorem v6_asks_echo_true {h : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {d : Slice U8}
    (h40 : 40 ≤ d.length) (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) (kind : byteAt (wire d.val) at_.val = 128)
    (whole : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire d.val))) (addr6 (destination6 (wire d.val)))
      (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) e) :
    v6.asks_echo h at_ d = ok true := by
  obtain ⟨asks, run, reads⟩ := v6_asks_echo_spec h at_ d h40 hle hend hsrc hdst hlim
  rw [run, reads.2 ⟨kind, whole⟩]

section Deliver

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Only an Echo Request waits for a place and its octets, when the host may owe its reply. Any other ICMPv6 message is read at
once. -/
theorem v6_deliver_icmp (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (link : fictionet_interface_packets.LinkCast)
    {h : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {d : Slice U8} {asks free : Bool} {reply most : Usize}
    (tail : h.tail = .Upper 58#u8 at_)
    (short : ¬ h.end > UScalar.cast .Usize core.num.U32.MAX) (asked : v6.asks_echo h at_ d = ok asks)
    (replies : v6.HEADER + core.num.Usize.saturating_sub h.end at_ = ok reply)
    (longest : icmp.Icmp.longest mem host.icmp = ok most)
    (read : icmp.Icmp.has_room mem host.icmp host.icmp.kept reply = ok free) :
    v6.deliver mem host now h link false d =
      let reads := fun host => do
        let (now1, host1) ← Host.tick mem host now
        v6.icmp mem host1 now1 false d
      if asks = true ∧ reply ≤ most then do
        let (room, host1) ← Host.room_for_answer mem host now reply
        if room then reads host1 else ok (.Done, host1)
      else reads host := by
  unfold v6.deliver
  rw [tail]
  simp only [lift, bind_ok, short, ↓reduceIte, show (58#u8 : U8) = v6.ICMP6 by
    unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl, replies, IpEffect.is_full_eq, asked, read, longest]
  by_cases full : host.icmp.len >= host.icmp.most
  · cases asks <;> simp only [full, decide_true, ↓reduceIte, Bool.false_eq_true, false_and, true_and]
  · cases free with
    | false => cases asks <;> simp only [full, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, true_and]
    | true =>
      rw [IpEffect.room_for_answer_free (not_le.mp full) read]
      simp only [full, decide_false, Bool.false_eq_true, bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ite_self]

end Deliver

end IpLayerV6
