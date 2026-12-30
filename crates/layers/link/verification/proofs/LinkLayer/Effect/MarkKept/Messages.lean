import LinkLayer.Effect.Discovery.AdmitSolicited
import LinkLayer.Effect.Discovery.RouterAdvertised
import LinkLayer.Effect.MarkKept.Addresses

/-! # The deferral mark is kept: the Neighbor Discovery messages that arrive -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkMarkKept

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
  {s : Link M A N O N6 R6 D6 Ow OU}

include mem

theorem admit_solicited_mark {now} {r}
    (run : discovery.Link.admit_solicited mem s now = ok r) : r.2.deferred = s.deferred := by
  obtain ⟨_, _⟩ := r
  cases (LinkEffect.admit_solicited_effect mem ..).mp run with
  | run _ prune _ =>
    cases prune with
    | pruned _ run => exact prune_owed_mark mem run
    | spare => rfl

theorem solicited_mark {now} {envelope} {target} {read} {r}
    (run : discovery.Link.solicited mem s now envelope target read = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.solicited
  mark_walk s.deferred [apply6_mark mem, found_duplicate_mark mem, admit_solicited_mark mem, owe_nd_mark mem]

theorem advertised_mark {now} {target} {flags} {tlla} {r}
    (run : discovery.Link.advertised mem s now target flags tlla = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.advertised
  mark_walk s.deferred [apply6_mark mem, found_duplicate_mark mem]

theorem redirected_mark {now} {target} {destination} {tlla} {r}
    (run : discovery.Link.redirected mem s now target destination tlla = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.redirected
  mark_walk s.deferred [apply6_mark mem]

theorem refresh_deadlines_mark {r}
    (run : discovery.Link.refresh_deadlines mem s = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.refresh_deadlines
  mark_walk s.deferred []

theorem router_lifetime_mark {now} {router} {seconds} {r}
    (run : discovery.Link.router_lifetime mem s now router seconds = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.router_lifetime
  mark_walk s.deferred [schedule_mark mem, routers_changed_mark mem]

theorem router_advertised_mark {now} {envelope} {read} {r}
    (run : discovery.Link.router_advertised mem s now envelope read = ok r) : r.deferred = s.deferred := by
  cases (LinkEffect.router_advertised_effect mem ..).mp run with
  | other => rfl
  | @advertised _ _ _ seconds _ _ _ _ s1 _ _ _ s2 s3 _ steps =>
    have learned : s1.deferred = s.deferred := apply6_mark mem steps.apply6
    have listed : s2.deferred = s1.deferred := (router_lifetime_mark mem steps.lifetime :)
    have told : s3.deferred = s2.deferred := by
      cases steps.report with
      | report _ owe => exact owe_parameters_mark mem owe
      | quiet => rfl
    have settled : (LinkEffect.raSolicited seconds now s3).deferred = s3.deferred := by
      unfold LinkEffect.raSolicited
      split_ifs <;> rfl
    have timed : r.deferred = (LinkEffect.raSolicited seconds now s3).deferred := by
      cases steps.deadlines with
      | refresh _ again => exact (refresh_deadlines_mark mem again :)
      | keep => rfl
    exact (((timed.trans settled).trans told).trans listed).trans learned

theorem router_solicited_mark {now source address r}
    (run : discovery.Link.router_solicited mem s now source address = ok r) : r.deferred = s.deferred := by
  revert run
  unfold discovery.Link.router_solicited
  mark_walk s.deferred [apply6_mark mem]

theorem discovery_mark {now} {from_} {p} {r}
    (run : discovery.Link.discovery mem s now from_ p = ok r) : r.2.deferred = s.deferred := by
  revert run
  unfold discovery.Link.discovery
  mark_walk s.deferred [timers_mark mem, expire_anycast_owed_mark mem, solicited_mark mem, advertised_mark mem,
    redirected_mark mem, router_advertised_mark mem, router_solicited_mark mem]

end LinkMarkKept
