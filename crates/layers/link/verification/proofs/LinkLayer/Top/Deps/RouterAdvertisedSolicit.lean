import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Effect.Nd.SampleFrom
import LinkLayer.Lemmas.Nd.NowRs

/-! # A Router Advertisement keeps `SolicitAtInv`

`router_advertised_solicitAtInv`, read through `router_advertised_effect`:
every step keeps the Router Solicitation fields (`rsFields`), except that a
nonzero router lifetime ends the solicitations (`solicit_at` is
`u64::MAX`) once one went, and before that sets `last_rs`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The Reachable Time step keeps the Router Solicitation fields. -/
private theorem raReachable_rs {n n1 : lm.NdState} {hop : U8} {reachable : U64}
    (h : LinkEffect.RaReachable lm.mem n hop reachable n1) : rsFields n1 = rsFields n := by
  cases h with
  | draw _ sample => rw [LinkEffect.Nd.sample_reachable_keeps lm.mem sample]; rfl
  | keep _ => rfl

/-- The parameters report keeps the Router Solicitation fields. -/
private theorem raReport_rs {before after out : lm.State} {told : U128}
    (h : LinkEffect.RaReport lm.mem before told after out) : rsFields out.nd = rsFields after.nd := by
  cases h with
  | report _ owe => exact (owe_parameters_now_rs owe).2
  | quiet _ => rfl

/-- The router solicitations' step keeps `SolicitAtInv`. -/
private theorem raSolicited_solicitAtInv {s : lm.State} (lifetime : U16) (now : U64)
    (hso : SolicitAtInv s) : SolicitAtInv (LinkEffect.raSolicited lifetime now s) := by
  unfold LinkEffect.raSolicited
  split_ifs with _ none_sent
  · intro planned
    rcases hso planned with first | ⟨some_sent, -⟩
    · exact .inl first
    · rw [none_sent] at some_sent; exact absurd some_sent (by decide)
  · exact fun planned => absurd rfl planned
  · exact hso

/-- The deadlines step keeps `SolicitAtInv`. -/
private theorem raDeadlines_solicitAtInv {s s' : lm.State} {timing : Bool} (hso : SolicitAtInv s)
    (h : LinkEffect.RaDeadlines lm.mem s timing s') : SolicitAtInv s' := by
  cases h with
  | refresh _ refresh _ =>
    refine solicitAtInv_of_rsFields ?_ hso
    unfold discovery.Link.refresh_deadlines at refresh
    obtain ⟨_, -, refresh⟩ := Library.bind_ok_inv refresh
    obtain ⟨_, -, refresh⟩ := Library.bind_ok_inv refresh
    obtain ⟨_, -, refresh⟩ := Library.bind_ok_inv refresh
    rw [ok.injEq] at refresh; rw [← refresh]; rfl
  | keep _ => exact hso

/-- A Router Advertisement keeps `SolicitAtInv`. -/
theorem router_advertised_solicitAtInv {st st' : lm.State} {t : U64} {env : ndwire.Envelope}
    {rd : ndwire.Read} (hra : discovery.Link.router_advertised lm.mem st t env rd = ok st')
    (hso : SolicitAtInv st) : SolicitAtInv st' := by
  cases (LinkEffect.router_advertised_effect lm.mem st t env rd st').mp hra with
  | other _ => exact hso
  | advertised steps =>
    have hso1 := solicitAtInv_of_rsFields (apply6_now_rs steps.apply6).2 hso
    have hdraw := raReachable_rs steps.draw
    have hso2 := solicitAtInv_of_rsFields ((router_lifetime_rs steps.lifetime).trans hdraw) hso1
    have hso3 := solicitAtInv_of_rsFields (raReport_rs steps.report) hso2
    exact raDeadlines_solicitAtInv (raSolicited_solicitAtInv _ _ hso3) steps.deadlines

end LinkLayerTop
