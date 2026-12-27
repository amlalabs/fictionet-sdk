import StackProofs.Top.Accept.MessagesWire
import Udp.Spec.ProtoSpec

/-! # The octets of a UDP datagram that UDP's rules accept

`udp_accepts`: a datagram with a right length and a right checksum, or none, is accepted, for the port in its octets
2 and 3 (RFC 768). -/

open Aeneas Aeneas.Std
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

theorem sum16_append {a b : List U8} (even : a.length % 2 = 0) : sum16 (a ++ b) = sum16 a + sum16 b := by
  simp only [sum16_eq_words16_sum, Wire.words16_sum_append a b even]

theorem sum16_of_word {l : List U8} (some_ : 2 ≤ l.length) : sum16 l = word l 0 + sum16 (l.drop 2) := by
  match l with
  | [] | [_] => simp at some_
  | a :: b :: rest => simp [sum16, word, octet]

/-- The two octets of a length or a protocol number, as a word. -/
private theorem sum16_two (n : Nat) (small : n < 65536) (rest : Wire.Bytes) :
    (Wire.words16 (Wire.byte (n / 256) :: Wire.byte n :: rest)).sum = n + (Wire.words16 rest).sum := by
  simp only [Wire.words16, List.sum_cons, Wire.byte_val]
  omega

/-- The checksum of a datagram as its octets have it, the field of the checksum counted as it is. -/
theorem udp_checksum {s d b : List U8} (hs : (ipWire s).length = 4) (hd : (ipWire d).length = 4) (least : 8 ≤ b.length)
    (short : b.length < 65536) (some_ : word b 6 ≠ 0)
    (sum : (sum16 (s ++ d) + 17 + b.length + sum16 b) % 65535 = 0) :
    word b 6 = Udp.transmittedChecksum (Udp.computedChecksum (.v4 (ipWire s) (ipWire d) hs hd) (ipWire b)) := by
  have even : (s ++ d).length % 2 = 0 := by simp only [ipWire_length] at hs hd; simp [hs, hd]
  have wire : Udp.toWire (Udp.pseudoHeader (.v4 (ipWire s) (ipWire d) hs hd) (ipWire b).length ++
      Udp.zeroChecksumField (ipWire b)) =
      (s ++ d) ++ (Wire.byte (17 / 256) :: Wire.byte 17 :: Wire.byte (b.length / 256) :: Wire.byte b.length ::
        (b.take 6 ++ (Wire.byte 0 :: Wire.byte 0 :: b.drop 8))) := by
    rw [ipWire_length]
    simp only [Udp.pseudoHeader, Udp.zeroChecksumField, ← ipWire_take, ← ipWire_drop, Udp.toWire, List.map_append,
      show ∀ l, List.map (fun x : UInt8 => (⟨x.toBitVec⟩ : U8)) (ipWire l) = l from toWire_ipWire]
    simp [Udp.beBytes, Wire.beBytes, Udp.protocolNumber]
    decide
  have field : sum16 b = sum16 (b.take 6) + word b 6 + sum16 (b.drop 8) := by
    conv_lhs => rw [← List.take_append_drop 6 b]
    rw [sum16_append (by simp; omega), sum16_of_word (l := b.drop 6) (by simp; omega), word_drop, List.drop_drop]
    simp only [Nat.reduceAdd]
    omega
  have total : (Wire.words16 (Udp.toWire (Udp.pseudoHeader (.v4 (ipWire s) (ipWire d) hs hd) (ipWire b).length ++
      Udp.zeroChecksumField (ipWire b)))).sum + word b 6 = sum16 (s ++ d) + 17 + b.length + sum16 b := by
    rw [wire, Wire.words16_sum_append _ _ even, sum16_two 17 (by decide), sum16_two _ short,
      Wire.words16_sum_append (b.take 6) _ (by simp; omega), sum16_two 0 (by decide), field]
    simp only [sum16_eq_words16_sum]
    omega
  have low := word_lt b 6
  rw [Udp.computedChecksum, Wire.internetChecksum, Wire.onesSum, Wire.foldCarries_eq, Udp.transmittedChecksum]
  split_ifs <;> omega

theorem udp_accepts {ctx : Udp.RecvCtx} {s d b : List U8} {src dst : List UInt8} {hs : src.length = 4}
    {hd : dst.length = 4} (addrs : ctx.addrs = .v4 src dst hs hd) (from_ : ipWire s = src) (to_ : ipWire d = dst) (valid : ctx.sourceInvalid = false)
    (any : ctx.refuseNoChecksum = false) (dest : Udp.SpecificDestinationValid ctx)
    (least : 8 ≤ b.length) (length : word b 4 = b.length)
    (sum : word b 6 = 0 ∨ (sum16 (s ++ d) + 17 + b.length + sum16 b) % 65535 = 0) :
    ∃ out, Udp.Receive ctx (ipWire b) (.accept out) ∧ out.dstPort = word b 2 := by
  subst from_ to_
  have six : ctx.addrs.isV6 = false := by rw [addrs]; rfl
  have parsed : Udp.parseHeader (ipWire b) = some ⟨word b 0, word b 2, word b 4, word b 6⟩ := by
    match b with
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] => simp at least
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      simp [ipWire, Udp.parseHeader, Udp.be16, Udp.toWire, Wire.beNat, word, octet]
  have whole : Udp.datagramBytes (ipWire b) ⟨word b 0, word b 2, word b 4, word b 6⟩ = ipWire b := by
    rw [Udp.datagramBytes, length, ← ipWire_length, List.take_length]
  refine ⟨⟨Udp.replyPort (word b 0), word b 2, Udp.datagramData (ipWire b) ⟨word b 0, word b 2, word b 4, word b 6⟩,
    ctx.addrs, word b 6 != 0, ctx.specificDestination⟩, ⟨_, parsed, ?_, valid, ?_, rfl, rfl, rfl, rfl, rfl, dest⟩, rfl⟩
  · exact ⟨by rw [length]; exact least, by rw [length, ipWire_length]⟩
  · by_cases none_ : word b 6 = 0
    · exact .inr ⟨none_, .inl six, .inl six, by simp [Udp.RefusesNoChecksum, any], by simp [none_]⟩
    · refine .inl ⟨none_, ?_, by simp [none_]⟩
      rw [Udp.ChecksumMatches, whole, addrs]
      exact udp_checksum hs hd least (by have := word_lt b 4; omega) none_ (sum.resolve_left none_)

#print axioms udp_accepts

end StackAccept
