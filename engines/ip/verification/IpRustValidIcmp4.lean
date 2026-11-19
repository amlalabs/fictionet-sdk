import IpRustReceive4
import FictionetEngineIp.Groups.receive_valid_icmp4

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

/-- The IPv4 ICMP checks accept exactly the messages the specification accepts. -/
theorem valid_icmp4_spec (c : IpSpec.Control) (v4 : c.ipv6 = false) (sl : Slice U8)
    (hv : octets sl.val = c.bytes) :
    ∃ b, receive.valid_icmp4 sl = ok b ∧ (b = true ↔ IpSpec.ValidIcmp c) := by
  have len : c.bytes.length = sl.val.length := by rw [← hv, octets_length]
  have checksum : IpSpec.ValidChecksum c ↔
      FictionetSpec.Ip.ChecksumVerifies (octets sl.val) := by
    simp [IpSpec.ValidChecksum, IpSpec.Control.checksumBytes, v4, hv]
  unfold receive.valid_icmp4
  by_cases short : Slice.len sl < 8#usize
  · refine ⟨false, by simp [short], ?_⟩
    have small : sl.val.length < 8 := by
      simpa [UScalar.lt_equiv, Slice.length] using short
    simp only [Bool.false_eq_true, false_iff, IpSpec.ValidIcmp]
    rintro ⟨_, long, _⟩
    omega
  · simp only [short, ↓reduceIte]
    have long : 8 ≤ sl.val.length := by
      simpa [UScalar.lt_equiv, Slice.length] using short
    obtain ⟨sum, hsum, hcheck⟩ := internet_spec sl
    rw [hsum, bind_ok]
    by_cases zero : sum = 0#u16
    · have zb : (sum != 0#u16) = false := by simp [zero]
      rw [zb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨kind, hkind, hkv⟩ := ok_of_spec
        (Slice.index_usize_spec sl 0#usize (by simp [Slice.length]; omega))
      rw [hkind, bind_ok]
      have kv : FictionetSpec.Ip.byteAt c.bytes 0 = kind.val := by
        rw [← hv]
        simp [FictionetSpec.Ip.byteAt, octets,
          List.getElem?_eq_getElem (show 0 < sl.val.length by omega), hkv, octet_toNat]
      have valid : IpSpec.ValidChecksum c := checksum.mpr (hcheck.mp (by simp [zero]))
      split <;>
        simp_all [IpSpec.ValidIcmp, IpSpec.icmpError4, UScalar.le_equiv,
          u_eq, mk_val]
    · have zb : (sum != 0#u16) = true := by simp [zero]
      refine ⟨false, by simp [zb], ?_⟩
      have invalid : ¬ IpSpec.ValidChecksum c := by
        intro valid
        have z := hcheck.mpr (checksum.mp valid)
        exact zero (UScalar.eq_of_val_eq (by simpa using z))
      simp [IpSpec.ValidIcmp, invalid]

end IpRust

#print axioms IpRust.valid_icmp4_spec
