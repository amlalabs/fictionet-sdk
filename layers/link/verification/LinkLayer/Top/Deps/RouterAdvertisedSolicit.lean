import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Effect.Nd.SampleFrom
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Deps.Now
import LinkLayer.Top.Deps.SolicitAtInv
import LinkLayer.Top.Deps.Takes

/-! # A Router Advertisement keeps `SolicitAtInv`

`router_advertised_solicitAtInv`, read through `router_advertised_effect`:
every step keeps the Router Solicitation fields (`rsFields`), except that a
nonzero router lifetime ends the solicitations (`solicit_at` is
`u64::MAX`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- The Reachable Time step keeps the Router Solicitation fields. -/
private theorem raReachable_rs {n n1 : ArrayNd} {hop : U8} {reachable : U64}
    (h : LinkEffect.RaReachable Mem n hop reachable n1) : rsFields n1 = rsFields n := by
  cases h with
  | draw _ sample => rw [LinkEffect.Nd.sample_reachable_keeps Mem sample]; rfl
  | keep _ => rfl

/-- The parameters report keeps the Router Solicitation fields. -/
private theorem raReport_rs {s1 s2 : ArrayLink} {n : ArrayNd} (h : LinkEffect.RaReport Mem s1 n s2)
    (hn : rsFields n = rsFields s1.nd) : rsFields s2.nd = rsFields s1.nd := by
  cases h with
  | report _ _ owe => exact (owe_up_now_rs owe).2.trans hn
  | quiet _ => exact hn

/-- `router_lifetime` keeps the Router Solicitation fields. -/
private theorem router_lifetime_rs {s2 s3 : ArrayLink} {t : U64} {r : U128} {lifetime : U16}
    (hrl : discovery.Link.router_lifetime Mem s2 t r lifetime = ok s3) :
    rsFields s3.nd = rsFields s2.nd := by
  unfold discovery.Link.router_lifetime at hrl
  obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
  split at hrl
  · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    split at hrl
    · obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
      obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
      obtain ⟨n1, hd1, hrl⟩ := bind_ok_elim hrl
      obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
      rw [ok.injEq] at hrl; rw [← hrl]
      exact by simpa [rsFields] using drop_router_rs hd1
    · rw [ok.injEq] at hrl; rw [← hrl]
  · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    split at hrl
    · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
      split at hrl
      · rw [ok.injEq] at hrl; rw [← hrl]
      · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨n1, hn1, hrl⟩ := bind_ok_elim hrl
        have h1 : rsFields n1 = rsFields s2.nd := by
          split at hn1
          · exact drop_router_rs hn1
          · rw [ok.injEq] at hn1; rw [← hn1]
        obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
        have hsc : rsFields s3.nd = rsFields n1 := by simpa [rsFields] using (schedule_now_rs hrl).2
        exact hsc.trans h1
    · obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
      obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
      simpa [rsFields] using (schedule_now_rs hrl).2

/-- Ending the router solicitations keeps `SolicitAtInv`. -/
private theorem raSolicited_solicitAtInv {s : ArrayLink} (lifetime : U16) (hso : SolicitAtInv s) :
    SolicitAtInv (LinkEffect.raSolicited lifetime s) := by
  unfold LinkEffect.raSolicited
  split
  · intro hc; exact absurd rfl hc
  · exact hso

/-- The deadlines step keeps `SolicitAtInv`. -/
private theorem raDeadlines_solicitAtInv {s s' : ArrayLink} {timing : Bool} (hso : SolicitAtInv s)
    (h : LinkEffect.RaDeadlines Mem s timing s') : SolicitAtInv s' := by
  cases h with
  | refresh _ refresh _ =>
    refine solicitAtInv_of_rsFields ?_ hso
    unfold discovery.Link.refresh_deadlines at refresh
    obtain ⟨_, -, refresh⟩ := bind_ok_elim refresh
    obtain ⟨_, -, refresh⟩ := bind_ok_elim refresh
    obtain ⟨_, -, refresh⟩ := bind_ok_elim refresh
    rw [ok.injEq] at refresh; rw [← refresh]; rfl
  | keep _ => exact hso

/-- A Router Advertisement keeps `SolicitAtInv`. -/
theorem router_advertised_solicitAtInv {st st' : ArrayLink} {t : U64} {env : ndwire.Envelope}
    {rd : ndwire.Read} (hra : discovery.Link.router_advertised Mem st t env rd = ok st')
    (hso : SolicitAtInv st) : SolicitAtInv st' := by
  cases (LinkEffect.router_advertised_effect Mem st t env rd st').mp hra with
  | other _ => exact hso
  | advertised steps =>
    have hso1 := solicitAtInv_of_rsFields (apply6_now_rs steps.apply6).2 hso
    have hdraw := raReachable_rs steps.draw
    have hso2 := solicitAtInv_of_rsFields (raReport_rs steps.report hdraw) hso1
    have hso3 := solicitAtInv_of_rsFields (router_lifetime_rs steps.lifetime) hso2
    exact raDeadlines_solicitAtInv (raSolicited_solicitAtInv _ hso3) steps.deadlines

end LinkLayerTop
