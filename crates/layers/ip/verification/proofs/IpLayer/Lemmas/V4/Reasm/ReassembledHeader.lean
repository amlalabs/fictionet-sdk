import RfcFormIpHost

/-! # The header of a datagram put together from fragments -/

open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The header of a datagram put together keeps the octets of the first fragment's header that rejoining does
not write: the version and header length, the Identification, the protocol, the addresses and the options. -/
theorem reassembledEcn4_octets {h : List UInt8} (long : 20 ≤ h.length) (n code : Nat) :
    (reassembledEcn4 h n code).length = h.length ∧
      ∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ 12 ≤ i → (reassembledEcn4 h n code)[i]? = h[i]? := by
  have sums : ∀ (b v : List UInt8), 20 ≤ b.length → v.length = 2 →
      (overwrite b 10 v).length = b.length ∧ ∀ i, i < 10 ∨ 12 ≤ i → (overwrite b 10 v)[i]? = b[i]? := by
    intro b v fits two
    refine ⟨by simp [overwrite]; omega, fun i away => ?_⟩
    unfold overwrite
    rcases away with before | after
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1; simp; omega
  have summed : ∀ (b : List UInt8), 20 ≤ b.length →
      (withChecksum b 10).length = b.length ∧ ∀ i, i < 10 ∨ 12 ≤ i → (withChecksum b 10)[i]? = b[i]? := by
    intro b fits
    obtain ⟨size, same⟩ := sums b [0, 0] fits rfl
    obtain ⟨size', same'⟩ := sums (overwrite b 10 [0, 0])
      (natBytes 2 (Wire.internetChecksum (toWire (overwrite b 10 [0, 0])))) (by omega) (by simp [natBytes])
    exact ⟨size'.trans size, fun i away => (same' i away).trans (same i away)⟩
  have edited : ∀ (raw : List UInt8) (tos : UInt8), raw.length = h.length →
      (∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ 12 ≤ i → raw[i]? = h[i]?) →
      (withChecksum ((withChecksum raw 10).set 1 tos) 10).length = h.length ∧
        ∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ 12 ≤ i → (withChecksum ((withChecksum raw 10).set 1 tos) 10)[i]? = h[i]? := by
    intro raw tos size octets
    obtain ⟨size1, same1⟩ := summed raw (by omega)
    obtain ⟨size2, same2⟩ := summed ((withChecksum raw 10).set 1 tos) (by rw [List.length_set]; omega)
    refine ⟨by rw [size2, List.length_set, size1, size], fun i kept => ?_⟩
    rw [same2 i (by omega), List.getElem?_set_ne (by omega), same1 i (by omega), octets i kept]
  refine edited _ _ (by simp) fun i kept => ?_
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]

/-- So it is as long as it says when the first fragment's header is. -/
theorem reassembledEcn4_headerLen {h : List UInt8} (long : 20 ≤ h.length) (whole : v4HeaderLen h = h.length) (n code : Nat)
    (body : List UInt8) : v4HeaderLen (reassembledEcn4 h n code ++ body) = h.length := by
  obtain ⟨size, kept⟩ := reassembledEcn4_octets long n code
  rw [← whole, v4HeaderLen, v4HeaderLen, v4Ihl, v4Ihl, byteAt, byteAt, List.getElem?_append_left (by omega), kept 0 (.inl rfl)]

end IpLayerTop
