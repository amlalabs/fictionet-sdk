import IpLayer.Top.Form.Taken
import IpLayer.Top.Runs.CachedRoutes

/-! # Where a cached route goes

The first hop of a path is its destination or a router (RFC 1122 section 3.3.1.1, RFC 4861 section 5.2). `Toward six R`
says it of the paths of one family, with a rule `R` for the routers. When the routers the host knows keep `R`, so does
each route it caches (`takenStep_toward`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

/-- The hop of an IPv6 path, or with `six` false of an IPv4 path, is its destination or a router with `R`. -/
def Toward (six : Bool) (R : List UInt8 → Prop) (k : PathKey) (hop : List UInt8) : Prop :=
  k.ipv6 = six → hop = k.destination ∨ R hop

/-- Each cached route of the family goes to its destination, or to a router with `R`. -/
def Routes (six : Bool) (R : List UInt8 → Prop) (paths : HostPaths) : Prop :=
  ∀ e ∈ paths.routes, Toward six R e.key e.gateway

/-- The default routers of the family are ones with `R`. -/
def Gateways (six : Bool) (R : List UInt8 → Prop) (cfg : HostConfig) : Prop := ∀ g ∈ defaultGateways cfg six, R g

variable {six : Bool} {R : List UInt8 → Prop} {wide cfg : HostConfig}
  {q q' : Whole.State} {ev : Whole.Ev} {paths paths' : HostPaths}
  {k : PathKey} {hop : List UInt8} {f : StackBoundary.Frame}

theorem Gateways.withStatic (gateways : Gateways six R cfg) {sg4 : Option U32} {sg6 : Option U128}
    (static4 : six = false → ∀ gw, sg4 = some gw → R (natBytes 4 gw.val))
    (static6 : six = true → ∀ gw, sg6 = some gw → R (natBytes 16 gw.val)) :
    Gateways six R (hostConfigWithStatic cfg sg4 sg6) := by
  intro g named
  cases six with
  | false =>
    cases sg4 with
    | none => exact gateways g named
    | some gw => rw [List.mem_singleton.mp named]; exact static4 rfl gw rfl
  | true =>
    cases sg6 with
    | none => exact gateways g named
    | some gw => rw [List.mem_singleton.mp named]; exact static6 rfl gw rfl

theorem Routes.entry (routes : Routes six R paths) {e : RouteEntry} (found : paths.route k = some e) :
    Toward six R k e.gateway := by
  have key : e.key = k := by simpa using List.find?_some found
  exact key ▸ routes e (List.mem_of_find?_eq_some found)

theorem firstHop_toward (first : FirstHop cfg paths k hop) (gateways : Gateways six R cfg)
    (routes : Routes six R paths) : Toward six R k hop := by
  intro same
  cases first with
  | onLink => exact .inl rfl
  | cached _ _ found => exact routes.entry found same
  | byDefault _ _ _ listed => exact .inr (gateways _ (same ▸ listed))

private theorem Routes.after (routes : Routes six R paths) {new : RouteEntry}
    (added : ∀ e ∈ paths'.routes, e ∈ paths.routes ∨ e = new) (toward : Toward six R new.key new.gateway) :
    Routes six R paths' :=
  fun e inside => (added e inside).elim (routes e) fun is => is ▸ toward

private theorem HandsLink6.routes {now : Nat} (hands : HandsLink6 cfg paths now f paths')
    (gateways : Gateways six R cfg) (routes : Routes six R paths) : Routes six R paths' :=
  routes.after hands.2.1.2.2.2.1 (firstHop_toward hands.1 gateways routes)

theorem answer4_toward {ch : Choices} {now : Nat} {p : List UInt8} {link : StackBoundary.LinkCast}
    {act : Icmp4Action} {owe : List StackBoundary.Frame} {cache : Pmtu4Cache} {longest : Nat}
    (answer : Answer4 cfg ch now paths cache longest p link act owe paths')
    (named : six = false → ∀ g : BitVec 32, R (natBytes 4 g.toNat)) (routes : Routes six R paths) :
    Routes six R paths' := by
  by_cases takes : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, -, right, wrong⟩ := answer.1 takes
    by_cases error : ∃ e, Icmp4HasError d.payload e
    · rw [(wrong error).2.2]; exact routes
    · obtain ⟨_, _, -, -, _, _, _, _, -, is⟩ := right (not_exists.mp error)
      split at is
      · rw [is.2]; exact routes
      · obtain ⟨-, ⟨taken, refused⟩, -⟩ := is
        exact (Classical.em _).elim (fun right =>
            have ⟨⟨_, _, _, added⟩, _⟩ := taken right
            routes.after added fun four => .inr (named four.symm _))
          fun wrong => refused wrong ▸ routes
      · obtain ⟨-, is⟩ := is
        have same : paths'.routes = paths.routes := by unfold TooBigReceived4 PathUpdated at is; grind
        exact fun e inside => routes e (same ▸ inside)
      · rw [is.2]; exact routes
  · rw [(answer.2 takes).2.2]; exact routes

/-- **A step of the host caches routes to their destination or to a router it knows.** An IPv4 Redirect may name any. -/
theorem takenStep_toward (step : TakenStep wide cfg ipChoices q ev q') (gateways : Gateways six R wide)
    (named : six = false → ∀ g : BitVec 32, R (natBytes 4 g.toNat)) (routes : Routes six R q.paths) :
    Routes six R q'.paths := by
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
    obtain ⟨_, paths, -, -, -, first, -, cached, after⟩ := step
    have new : Routes six R paths := by
      split at cached
      · exact cached ▸ routes
      · rename_i begins
        rw [OwedHop, ite_eq_right begins] at first
        exact routes.after cached.2.2.2.1 (firstHop_toward first gateways routes)
    split at after
    · subst after; exact new
    · obtain ⟨_, _, _, rfl⟩ := after; exact new
  | icmp4 => obtain ⟨-, -, -, _, _, answer, -, rfl⟩ := step; exact answer4_toward answer named routes
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, answer, -, rfl⟩ := step
    exact answer4_toward answer named routes
  | _ => exact caches.elim

end IpLayerTop
