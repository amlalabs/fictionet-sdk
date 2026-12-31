import FictionetLayerUdp.Groups.fits
import Library
import UdpLayer.Effect.Header
import UdpLayer.Top.LengthAllowed
import UdpLayer.Top.Limits

/-! # Effect of `fits`

Whether a datagram of `len` octets of data is no longer than the Length fields can say for its destination's family,
its header included. The only proof that opens `fits`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

theorem fits_eq (remote : fictionet_core.addresses.Address) (len : Usize) :
    fits remote len = ok (decide (UdpLayerRfc.LengthAllowed remote len)) := by
  have limit (most : Usize) (room : 8 ≤ most.val) : ∃ i, most - HEADER = ok i ∧ i.val + 8 = most.val := by
    obtain ⟨i, run, val⟩ := Library.ok_of_spec (Usize.sub_spec (x := most) (y := HEADER)
        (by rw [UdpLayerSend.header_val]; exact room))
    have := val.1
    have := UdpLayerSend.header_val
    exact ⟨i, run, by omega⟩
  unfold fits UdpLayerRfc.LengthAllowed
  cases remote with
  | V4 _ =>
    obtain ⟨i, run, val⟩ := limit LENGTH4_MAX (by rw [UdpLayerTop.length4_max_val]; decide)
    rw [UdpLayerTop.length4_max_val] at val
    simp only [run, bind_ok, UdpLayerRfc.toAddress, Udp.Host.Address.isV4, Udp.Host.lengthLimit, Udp.headerLen, ok.injEq]
    exact decide_eq_decide.mpr ⟨fun h => by have : len.val ≤ i.val := h; simp; omega,
      fun h => by show len.val ≤ i.val; simp at h; omega⟩
  | V6 _ =>
    obtain ⟨i, run, val⟩ := limit LENGTH6_MAX (by rw [UdpLayerTop.length6_max_val]; decide)
    rw [UdpLayerTop.length6_max_val] at val
    simp only [run, bind_ok, UdpLayerRfc.toAddress, Udp.Host.Address.isV4, Udp.Host.lengthLimit, Udp.headerLen, ok.injEq]
    exact decide_eq_decide.mpr ⟨fun h => by have : len.val ≤ i.val := h; simp; omega,
      fun h => by show len.val ≤ i.val; simp at h; omega⟩

end UdpEffect
