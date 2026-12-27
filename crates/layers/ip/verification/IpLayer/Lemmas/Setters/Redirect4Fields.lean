import FictionetLayerIp.Groups.Redirect4

/-! # A taken Redirect as the tuple the call carries

`IpCall.gateway4` carries the Redirect a caller took out as its five fields (source,
destination, TOS, gateway, and the first hop before), and `Ip::set_gateway4` takes a
`Redirect4`. `redirect4Fields` and `redirect4OfFields` go between the two, each the
other's inverse. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerSetters

/-- The fields of a taken Redirect, in the order the call carries them. -/
def redirect4Fields (r : Redirect4) : U32 × U32 × U8 × U32 × Option U32 :=
  (r.source, r.destination, r.tos, r.gateway, r.router)

/-- The Redirect the call's fields name. -/
def redirect4OfFields : U32 × U32 × U8 × U32 × Option U32 → Redirect4
  | (source, destination, tos, gateway, router) =>
    { source := source, destination := destination, tos := tos, gateway := gateway,
      router := router }

theorem redirect4OfFields_fields (r : Redirect4) : redirect4OfFields (redirect4Fields r) = r := rfl

theorem redirect4Fields_ofFields (f : U32 × U32 × U8 × U32 × Option U32) :
    redirect4Fields (redirect4OfFields f) = f := by
  obtain ⟨_, _, _, _, _⟩ := f
  rfl

end IpLayerSetters
