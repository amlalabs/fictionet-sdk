import TcpProtoSpec.SendStream

/-! # The effective send width on the lifted line (`TcpLayerTopAdoptedWidth`)

The engine keeps SND.UNA and SND.WL2 as 64-bit positions on the unwrapped
line and the send window as a width that `take_window` saturates: an ACK
that moves SND.UNA from `U` to `A` without a window update leaves
`sub0(window, A - U)`, so the width is `sub0(WL2 + SND.WND, SND.UNA)` on that
line once our SYN is acknowledged. RFC side, `SndState.effWnd` keeps the
same width step by step (`effectiveWindow`).

* `wrapped_width_exact`: the 32-bit formula `if lt32 una edge then edge - una
  else 0` with `edge = WL2 + SND.WND` agrees with the lifted
  `sub0(WL2 + SND.WND, SND.UNA)` exactly when the lifted distance
  `D = WL2 + SND.WND - SND.UNA` lies in `[-2^31, 2^31)`.
* `wrapped_width_wraps`: past that interval it does not: an edge
  `2^31 + 1` behind SND.UNA reads as `2^31 - 1` octets ahead. Repeated
  stale ACKs of zero-window probes move SND.UNA that far past a retained
  edge, so the width is kept step by step rather than recomputed modulo
  2^32.
* `sub0_take`: the step itself: `sub0(sub0(E, U), A - U) = sub0(E, A)` for
  `U ≤ A`, and `(A + W) - A = W` for an adopted window.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopAdoptedWidth

private theorem u32_edge_sub (unaL wl2L w : Nat) :
    (UInt32.ofNat wl2L + UInt32.ofNat w - UInt32.ofNat unaL).toNat =
      (wl2L + w + 4294967296 - unaL % 4294967296) % 4294967296 := by
  simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat']
  have h1 : unaL % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h2] at h1 ⊢
  omega

/-- The 32-bit width from SND.UNA to the edge WL2 + SND.WND is the lifted
`sub0(WL2 + SND.WND, SND.UNA)` on the interval `-2^31 ≤ D < 2^31`,
`D = WL2 + SND.WND - SND.UNA` on the unwrapped line. -/
theorem wrapped_width_exact (unaL wl2L w : Nat)
    (hlo : unaL ≤ wl2L + w + 2 ^ 31) (hhi : wl2L + w < unaL + 2 ^ 31) :
    (let una := UInt32.ofNat unaL
     let edge := UInt32.ofNat wl2L + UInt32.ofNat w
     if lt32 una edge then (edge - una).toNat else 0) = wl2L + w - unaL := by
  dsimp only
  rw [SendStream.lt32_toNat, u32_edge_sub]
  have h2 : (2 : Nat) ^ 31 = 2147483648 := by decide
  rw [h2] at hlo hhi
  by_cases hD : unaL < wl2L + w
  · have hm : (wl2L + w + 4294967296 - unaL % 4294967296) % 4294967296 = wl2L + w - unaL := by
      omega
    rw [hm]
    have hp : 0 < wl2L + w - unaL := by omega
    have hq : wl2L + w - unaL < 2147483648 := by omega
    simp [hp, hq]
  · have hz : wl2L + w - unaL = 0 := by omega
    rw [hz]
    by_cases hp : 0 < (wl2L + w + 4294967296 - unaL % 4294967296) % 4294967296
    · have hq : ¬ (wl2L + w + 4294967296 - unaL % 4294967296) % 4294967296 < 2147483648 := by
        omega
      simp [hq]
    · simp [hp]

/-- Past the interval the 32-bit width is wrong: with the edge `2^31 + 1`
behind SND.UNA the lifted width is 0 but the modular test reads the edge as
`2^31 - 1` ahead. -/
theorem wrapped_width_wraps (wl2L : Nat) :
    (let una := UInt32.ofNat (wl2L + 2 ^ 31 + 1)
     let edge := UInt32.ofNat wl2L + UInt32.ofNat 0
     if lt32 una edge then (edge - una).toNat else 0) = 2 ^ 31 - 1 ∧
    wl2L + 0 - (wl2L + 2 ^ 31 + 1) = 0 := by
  dsimp only
  rw [SendStream.lt32_toNat, u32_edge_sub]
  have hm : (wl2L + 0 + 4294967296 - (wl2L + 2 ^ 31 + 1) % 4294967296) % 4294967296 =
      2147483647 := by
    have h2 : (2 : Nat) ^ 31 = 2147483648 := by decide
    rw [h2]; omega
  rw [hm]
  exact ⟨by decide, by omega⟩

/-- The saturating step: an ACK from `U` to `A` without a window update
takes `A - U` octets off the width; an adopted window measured from
`WL2 = A` has width SND.WND. -/
theorem sub0_take (E U A w : Nat) (h : U ≤ A) :
    E - U - (A - U) = E - A ∧ A + w - A = w := by
  omega

end TcpLayerTopAdoptedWidth
