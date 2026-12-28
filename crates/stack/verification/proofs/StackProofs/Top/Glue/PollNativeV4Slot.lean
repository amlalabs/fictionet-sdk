import FictionetLayerIp

/-! The IPv4 Redirect and the last IPv4 route a native host keeps. -/

open Aeneas Aeneas.Std fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native IPv4 Redirect slot and last IPv4 route of a host. -/
structure V4Slot where
  set : Bool
  source : U32
  destination : U32
  tos : U8
  gateway : U32
  router : U32
  last : U32 × Option U32

abbrev v4SlotOf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : V4Slot :=
  ⟨h.redirect4_set, h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_gw, h.redirect4_router, h.last4⟩

end StackGlue.Poll
