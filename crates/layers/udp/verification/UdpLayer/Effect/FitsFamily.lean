import FictionetLayerUdp.Groups.fits
import UdpLayer.Effect.Header
import UdpLayer.Top.Limits
import FictionetLayerUdp.Groups.fits_family

/-! # Effect of `fits_family`

Whether a queued datagram of `len` octets of data fits the UDP length field and
IP's limit for its family, eight octets of header included. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSend

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem fits_spec (len lm sm : Usize) (h8 : 8 ≤ lm.val) :
    ∃ b, fits len lm sm = ok b ∧ (b = true ↔ len.val + 8 ≤ lm.val ∧ len.val + 8 ≤ sm.val) := by
  unfold fits
  have hH : HEADER.val = 8 := header_val
  obtain ⟨i, hi, hiv⟩ : ∃ i : Usize, lm - HEADER = ok i ∧ i.val = lm.val - 8 := by
    have := Usize.sub_spec (x := lm) (y := HEADER) (by rw [hH]; exact h8)
    obtain ⟨i, hi, hv⟩ := ok_of_spec this
    exact ⟨i, hi, by rw [hv.1, hH]⟩
  rw [hi, bind_ok]
  by_cases hg : len > i
  · refine ⟨false, by simp [hg], ?_⟩
    have : i.val < len.val := hg
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h
    omega
  · have hle : len.val ≤ lm.val - 8 := by
      have : ¬ i.val < len.val := hg
      omega
    have hb : len.val + 8 ≤ Usize.max := by
      have := lm.hBounds
      scalar_tac
    obtain ⟨j, hj, hjv⟩ : ∃ j : Usize, HEADER + len = ok j ∧ j.val = len.val + 8 := by
      have := Usize.add_spec (x := HEADER) (y := len) (by rw [hH]; omega)
      obtain ⟨j, hj, hv⟩ := ok_of_spec this
      exact ⟨j, hj, by rw [hv, hH]; omega⟩
    refine ⟨decide (j ≤ sm), by simp [hg, hj], ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      have : j.val ≤ sm.val := h
      omega
    · intro ⟨_, h⟩
      show j.val ≤ sm.val
      omega

/-- To an IPv4 remote. -/
theorem fits_family_v4 (a : Std.Array U8 4#usize) (len size4 size6 : Usize) :
    ∃ b, fits_family (.V4 a) len size4 size6 = ok b ∧
      (b = true ↔ len.val + 8 ≤ 65515 ∧ len.val + 8 ≤ size4.val) := by
  unfold fits_family
  have limit := fits_spec len LENGTH4_MAX size4 (by rw [UdpLayerTop.length4_max_val]; omega)
  rw [UdpLayerTop.length4_max_val] at limit
  exact limit

/-- To an IPv6 remote. -/
theorem fits_family_v6 (a : Std.Array U8 16#usize) (len size4 size6 : Usize) :
    ∃ b, fits_family (.V6 a) len size4 size6 = ok b ∧
      (b = true ↔ len.val + 8 ≤ 65535 ∧ len.val + 8 ≤ size6.val) := by
  unfold fits_family
  have limit := fits_spec len LENGTH6_MAX size6 (by rw [UdpLayerTop.length6_max_val]; omega)
  rw [UdpLayerTop.length6_max_val] at limit
  exact limit

end UdpLayerSend
