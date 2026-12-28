import FictionetRouter.Groups.options_has_route
import Library
import RouterProofs.Effect.Options.RouteOf

/-! # Checking whether an IPv4 header holds a source route -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem has_route_spec (header : Slice U8) (hfit : header.length + 256 ≤ Usize.max) :
    options.has_route header ⦃ _ => True ⦄ := by
  unfold options.has_route
  step with route_of_spec header hfit as ⟨_, _⟩

theorem has_route_total (header : Slice U8) (hfit : header.length + 256 ≤ Usize.max) :
    ∃ b, options.has_route header = ok b :=
  let ⟨b, hb, _⟩ := Library.ok_of_spec (has_route_spec header hfit)
  ⟨b, hb⟩

end RouterProofs.Effect.Options
