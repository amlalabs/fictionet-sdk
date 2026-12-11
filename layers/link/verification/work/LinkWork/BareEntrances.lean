import LinkWork.HeaderWork
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wrap
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_want

/-! # Work of the bare-medium public send views -/

open Aeneas Aeneas.Std Result Counted LinkLayerState
set_option autoImplicit false

namespace fictionet_layer_link.Counted

theorem Link.decide_bare_work (self : ArrayLink) (request : fictionet_interface_packets.Frame U32)
    (bare : self.medium = Medium.Ip) :
    Bounded (Link.decide Mem self request)
      (1 + (Link.supports_family.cost + Link.fits_mtu.cost)) := by
  unfold Link.decide
  rw [bare]
  simp only [Counted.c_pure_bind_value, ↓reduceIte]
  apply (Bounded.bind_tick (K := Link.supports_family.cost + Link.fits_mtu.cost))
  apply Bounded.bind (K₂ := Link.fits_mtu.cost) (Link.supports_family.bounded Mem self request.next_hop)
  intro b
  cases b with
  | false => exact Bounded.pure_le _ _
  | true =>
    simp only [↓reduceIte]
    rw [← Nat.add_zero Link.fits_mtu.cost]
    apply Bounded.bind (K₂ := 0) (Link.fits_mtu.bounded Mem self request)
    intro b
    cases b <;> exact Bounded.pure _

theorem Link.header_bare_work (self : ArrayLink) (request : fictionet_interface_packets.Frame U32)
    (bare : self.medium = Medium.Ip) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem self request)
      (1 + (1 + (Link.supports_family.cost + Link.fits_mtu.cost))) :=
  Link.header_work self request (Link.decide_bare_work self request bare)

theorem Link.wrap_bare_work (self : ArrayLink) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (out : Slice U8)
    (bare : self.medium = Medium.Ip) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem self now request out) 1 := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
  rw [bare]
  simp only [Counted.c_pure_bind_value, ↓reduceIte]
  apply (Bounded.bind_tick (K := 0))
  exact Bounded.pure _

theorem Link.want_bare_work (self : ArrayLink) (now : U64)
    (request : fictionet_interface_packets.Frame U32) (bare : self.medium = Medium.Ip) :
    Bounded (Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem self now request) 1 := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
  rw [bare]
  simp only [Counted.c_pure_bind_value, ↓reduceIte]
  apply (Bounded.bind_tick (K := 0))
  exact Bounded.pure _

end fictionet_layer_link.Counted
