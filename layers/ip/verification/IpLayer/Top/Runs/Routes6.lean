import IpLayer.Top.Form.Taken
import IpLayer.Top.Runs.CachedRoutes

/-! # Where a cached IPv6 route goes

The first hop of an IPv6 path is its destination or a router (RFC 4861 section 5.2). `Toward6 R` says it with a rule `R` for
the routers. When the routers the host knows keep `R`, so does each route it caches (`takenStep_routes6`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

/-- The hop of an IPv6 path is its destination, or a router with `R`. -/
def Toward6 (R : List UInt8 → Prop) (k : PathKey) (hop : List UInt8) : Prop := k.ipv6 = true → hop = k.destination ∨ R hop

/-- Each cached IPv6 route goes to its destination, or to a router with `R`. -/
def Routes6 (R : List UInt8 → Prop) (paths : HostPaths) : Prop := ∀ e ∈ paths.routes, Toward6 R e.key e.gateway

/-- The default routers for IPv6 are ones with `R`. -/
def Gateways6 (R : List UInt8 → Prop) (cfg : HostConfig) : Prop := ∀ g ∈ cfg.gateways6, R g

variable {R : List UInt8 → Prop} {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {paths paths' : HostPaths}
  {k : PathKey} {hop : List UInt8} {f : StackBoundary.Frame}

theorem Gateways6.withStatic (gateways : Gateways6 R cfg) (sg4 : Option U32) {sg6 : Option U128}
    (static : ∀ gw, sg6 = some gw → R (natBytes 16 gw.val)) : Gateways6 R (hostConfigWithStatic cfg sg4 sg6) := by
  cases sg6 with
  | none => exact gateways
  | some gw => intro g named; rw [List.mem_singleton.mp named]; exact static gw rfl

theorem Routes6.entry (routes : Routes6 R paths) {e : RouteEntry} (found : paths.route k = some e) :
    Toward6 R k e.gateway := by
  have key : e.key = k := by simpa using List.find?_some found
  exact key ▸ routes e (List.mem_of_find?_eq_some found)

theorem firstHop_toward (first : FirstHop cfg paths k hop) (gateways : Gateways6 R cfg) (routes : Routes6 R paths) :
    Toward6 R k hop := by
  intro six
  cases first with
  | onLink => exact .inl rfl
  | cached _ _ found => exact routes.entry found six
  | byDefault _ _ _ listed => rw [defaultGateways, six] at listed; exact .inr (gateways _ listed)

private theorem Routes6.after (routes : Routes6 R paths) {new : RouteEntry}
    (added : ∀ e ∈ paths'.routes, e ∈ paths.routes ∨ e = new) (toward : Toward6 R new.key new.gateway) :
    Routes6 R paths' :=
  fun e inside => (added e inside).elim (routes e) fun is => is ▸ toward

private theorem HandsLink6.routes {now : Nat} (hands : HandsLink6 cfg paths now f paths')
    (gateways : Gateways6 R cfg) (routes : Routes6 R paths) : Routes6 R paths' :=
  routes.after hands.2.1.2.2.2.1 (firstHop_toward hands.1 gateways routes)

theorem answer4_routes6 {ch : Choices} {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} (answer : Answer4 cfg ch now paths p link act owe paths')
    (routes : Routes6 R paths) : Routes6 R paths' := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, -, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · rw [(wrong error).2.2]; exact routes
    · obtain ⟨_, _, -, -, _, _, _, _, _, -, is⟩ := right (not_exists.mp error)
      split at is
      · rw [is.2]; exact routes
      · obtain ⟨-, ⟨taken, refused⟩, -⟩ := is
        exact (Classical.em _).elim (fun right => routes.after (taken right).2.1 nofun) fun wrong => refused wrong ▸ routes
      · obtain ⟨-, is⟩ := is
        have same : paths'.routes = paths.routes := by unfold TooBigReceived4 PathUpdated at is; grind
        exact fun e inside => routes e (same ▸ inside)
      · rw [is.2]; exact routes
  · rw [(answer.2 takes).2.2]; exact routes

/-- **A step of the host caches IPv6 routes to their destination or to a router it knows.** -/
theorem takenStep_routes6 (step : TakenStep wide cfg ipChoices q ev q') (gateways : Gateways6 R wide)
    (routes : Routes6 R q.paths) : Routes6 R q'.paths := by
  rcases takenStep_routes step with caches | fewer
  swap
  · exact fun e inside => routes e (fewer inside)
  cases ev with
  | send4 now clock req r =>
    obtain ⟨-, _, sent, -, -, -, rfl⟩ := step
    cases r with
    | sent =>
      obtain ⟨_, -, _, ⟨-, first, cached, -⟩, -⟩ := sent
      exact routes.after cached.2.2.2.1 (firstHop_toward first gateways routes)
    | refused => obtain ⟨rfl, -⟩ := sent; exact routes
    | localError => obtain rfl := sent; exact routes
  | send6 =>
    obtain ⟨-, -, -, -, -, _, _, sent, rfl⟩ := step
    rcases sent with ⟨-, rfl, -⟩ | ⟨f, -, -, hands, -⟩ | ⟨-, -, _, _, _, _, pkts, -, -, fragments, count, each, -⟩
    · exact routes
    · exact HandsLink6.routes hands gateways routes
    · have ⟨_, two, same, _⟩ := fragments
      have some_ : 0 < pkts.length := by omega
      have pair : (pkts[0], _) ∈ pkts.zip _ :=
        List.mem_iff_getElem.mpr ⟨0, by rw [List.length_zip, count]; omega, List.getElem_zip⟩
      exact HandsLink6.routes (each _ pair).2.2 gateways routes
  | out now f =>
    obtain ⟨_, paths, -, -, -, first, cached, after⟩ := step
    have new : Routes6 R paths := routes.after cached.2.2.2.1 (firstHop_toward first gateways routes)
    split at after
    · subst after; exact new
    · obtain ⟨_, _, _, rfl⟩ := after; exact new
  | icmp4 => obtain ⟨-, -, -, _, _, answer, -, rfl⟩ := step; exact answer4_routes6 answer routes
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, -, rfl⟩ := step
    exact answer4_routes6 answer routes
  | _ => exact caches.elim

end IpLayerTop
