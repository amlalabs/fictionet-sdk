import LinkWork.HeaderWork
import FictionetLayerLinkCounted.Link_Insts_Fictionet_coreLayerLayerFrameU32DeviceSendRefusal_wrap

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
  bound_done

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
  bound_done

end fictionet_layer_link.Counted
