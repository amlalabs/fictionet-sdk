import FictionetRouter.Groups.options_is_strict
import Library
import RouterProofs.Effect.Options.RouteOf

/-! # Checking whether an IPv4 header holds a strict source route -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem is_strict_spec (header : Slice U8) (hfit : header.length + 256 ≤ Usize.max) :
    options.is_strict header ⦃ _ => True ⦄ := by
  unfold options.is_strict
  step with route_of_spec header hfit as ⟨o, ho⟩
  cases o with
  | none => simp [WP.spec_ok]
  | some pos =>
    step as ⟨_, _⟩

theorem is_strict_total (header : Slice U8) (hfit : header.length + 256 ≤ Usize.max) :
    ∃ b, options.is_strict header = ok b :=
  let ⟨b, hb, _⟩ := Library.ok_of_spec (is_strict_spec header hfit)
  ⟨b, hb⟩

end RouterProofs.Effect.Options
