import FictionetLayerIp.Groups.Acquiring

/-! # The Redirect a host has in force: `redirOf` -/

open Aeneas.Std fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The 1-entry IPv4 Redirect cache extracted from `Host`. -/
def redirOf
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Option (U32 × U32 × U8 × U32) :=
  if h.redirect4_set then some (h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_gw)
  else none

/-- What holds of a Redirect that is held holds, or there is none. -/
theorem redirOf_none_or {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {p : Prop} (held : h.redirect4_set = true → p) :
    redirOf h = none ∨ p := by
  cases set : h.redirect4_set with
  | false => exact .inl (by simp [redirOf, set])
  | true => exact .inr (held set)

end IpLayerHost
