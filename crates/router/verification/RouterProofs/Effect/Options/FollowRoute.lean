import FictionetRouter.Groups.options_follow_route_loop
import RouterProofs.Effect.Options.FollowOne
import RouterProofs.Effect.Options.RouteOf

/-! # Following an IPv4 source route option to the next router hop

`options.follow_route_loop` and `options.follow_route` terminate and preserve
the header's length whenever the source route option satisfies `SourceRoutesOk`
and `interface.owns` is total. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Options

theorem follow_route_loop_spec {D : Type} (hOwns : OwnsTotal D)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize) (j : Usize)
    (h20 : 20 ≤ header.length) (h60 : header.length ≤ 60)
    (hj20 : 20 ≤ j.val)
    (hj1 : j.val + 1 < header.length)
    (hfit : j.val + header.val[j.val + 1]!.val ≤ header.length)
    (hopt : RouteOptOk header.val[j.val + 1]!.val header.val[j.val + 2]!.val) :
    options.follow_route_loop header ports orig me j ⦃ header' =>
      header'.length = header.length ⦄ := by
  generalize hk : header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val = k
  induction k using Nat.strong_induction_on generalizing header with
  | _ k ih =>
    subst hk
    rw [options.follow_route_loop]
    step with follow_one_spec hOwns header j ports orig me h20 h60 hj20 hj1 hfit hopt
      as ⟨b, header1, hlen1, hsz1, hopt1, hinc⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      exact hlen1
    | true =>
      simp only [↓reduceIte]
      obtain ⟨hple, hptr_inc⟩ := hinc rfl
      have hdec : header1.val[j.val + 1]!.val + 1 - header1.val[j.val + 2]!.val <
          header.val[j.val + 1]!.val + 1 - header.val[j.val + 2]!.val := by
        rw [hsz1, hptr_inc]; omega
      apply WP.spec_mono (ih _ hdec header1 (by omega) (by omega) (by omega)
        (by rw [hsz1, hlen1]; exact hfit) hopt1 rfl)
      intro header' hlen'
      exact hlen'.trans hlen1

theorem follow_route_spec {D : Type} (hOwns : OwnsTotal D)
    (header : Slice U8) (ports : Slice (interface.Port D))
    (orig : rules.Origin) (me : Array U8 4#usize)
    (hvalid : SourceRoutesOk header) :
    options.follow_route header ports orig me ⦃ header' =>
      header'.length = header.length ⦄ := by
  unfold options.follow_route
  step with route_of_valid header hvalid as ⟨o, ho⟩
  cases o with
  | none => simp [WP.spec_ok]
  | some pos =>
    obtain ⟨hp20, hp1, hfit, hopt⟩ := ho
    exact follow_route_loop_spec hOwns header ports orig me pos hvalid.1 hvalid.2.1 hp20 hp1 hfit hopt

end RouterProofs.Effect.Options
