import Checksum

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine Wire UdpChecksum
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpChecksumSpec

/-- Address conversion preserves every octet supplied to the checksum. -/
theorem address_octets (a : Address) : (addressBytes a).map octet = (addr a).octets := by
  cases a <;>
    simp only [addressBytes, addr, UdpSpec.Address.octets, beBytes, octs,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Nat.reducePow, Nat.div_one, Nat.div_div_eq_div_mul, Nat.reduceMul]
  all_goals simp only [List.cons.injEq, and_true]
  all_goals repeat' constructor

/-- Converting bytes preserves the padded network-order word sum. -/
theorem words_spec : ∀ l : Bytes, (words16 l).sum = UdpSpec.words (l.map octet)
  | [] => rfl
  | [a] => by simp [words16, UdpSpec.words, octet, Nat.mul_comm]
  | a :: b :: xs => by
    simp only [words16, List.sum_cons, List.map_cons, UdpSpec.words, UdpSpec.word_val, octet]
    rw [words_spec xs]
    omega

theorem address_even (a : Address) : (addressBytes a).length % 2 = 0 := by
  cases a <;> simp [addressBytes]

theorem word_prefix (w : U16) (xs : Bytes) :
    (words16 (beBytes 2 w.val ++ xs)).sum = w.val + (words16 xs).sum := by
  have hw : w.val < 65536 := by scalar_tac
  simp only [beBytes, Nat.reducePow, Nat.div_one, List.cons_append, List.nil_append,
    words16, List.sum_cons, Wire.byte_val]
  omega

/-- UDP's checksum is the one's complement of the specification's
pseudo-header, header and padded payload sum. -/
theorem checksum_refines (source destination : Address) (ports : U16 × U16)
    (length field : U16) (data : Slice U8) :
    checksum source destination ports length field data ⦃ v =>
      v.val = 65535 - foldCarries (UdpSpec.pseudoSum (addr source) (addr destination) length.val +
        ports.1.val + ports.2.val + length.val + field.val + UdpSpec.words (data.val.map octet)) ⦄ := by
  apply WP.spec_mono (checksum_spec source destination ports length field data)
  intro v hv
  rw [hv, internetChecksum, onesSum]
  simp only [List.append_assoc]
  rw [words16_sum_append _ _ (address_even source),
    words16_sum_append _ _ (address_even destination)]
  rw [show (17 : Nat) = (17#u16).val from rfl, word_prefix,
    word_prefix, word_prefix, word_prefix, word_prefix, word_prefix]
  rw [words_spec, words_spec, words_spec, address_octets, address_octets]
  simp only [UdpSpec.pseudoSum, Nat.add_assoc]
  rfl

#print axioms checksum_refines

end UdpChecksumSpec
