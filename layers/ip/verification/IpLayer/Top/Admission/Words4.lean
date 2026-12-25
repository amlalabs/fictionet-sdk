import IpLayer.Top.Form.AdmissionView

/-! # The addresses in an IPv4 header, as octets and as words -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The four octets of an IPv4 address in a datagram. -/
theorem slice4_word {bytes : List UInt8} {at_ : Nat} (long : at_ + 4 ≤ bytes.length) {word : U32}
    (value : word.val = be32 bytes at_) : slice bytes at_ 4 = natBytes 4 word.val := by
  have len : (slice bytes at_ 4).length = 4 := by simp [slice]; omega
  rw [← beNat_slice4] at value
  rw [← natBytes_addr4 (slice bytes at_ 4) len]
  congr 1
  simp only [addr4, BitVec.toNat_ofNat]
  rw [← value]
  exact Nat.mod_eq_of_lt (by simpa using u32_lt word)

/-- The path of a datagram, by the words of its header. -/
theorem key4_words {bytes : List UInt8} (long : 20 ≤ bytes.length) : Whole.key4 bytes =
    ⟨false, natBytes 4 (wireSource4 bytes).val, natBytes 4 (wireDestination4 bytes).val, (wireTos4 bytes).val⟩ := by
  have small (at_ : Nat) : be32 bytes at_ < 2 ^ 32 := by
    rw [← beNat_slice4]; exact beNat_lt _ _ _
  rw [Whole.key4, source4, destination4,
    slice4_word (word := wireSource4 bytes) (by omega) (Nat.mod_eq_of_lt (small 12)),
    slice4_word (word := wireDestination4 bytes) (by omega) (Nat.mod_eq_of_lt (small 16))]
  exact congrArg (PathKey.mk _ _ _) (Nat.mod_eq_of_lt (Ipv4Encode.byteAt_lt bytes 1)).symm

end IpLayerTop
