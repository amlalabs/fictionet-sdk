import IpLayer.Lemmas.Setters.Gateway4Host
import IpLayer.Lemmas.Setters.KeepRedirect4
import IpLayer.Lemmas.Setters.Redirect4Fields
import RfcFormIpReading

/-! # The route cache after the IPv4 default gateway changed

What `keep_redirect4` checks of a Redirect handed in is what makes it stand
(`stands_iff_keeps`); the host's own Redirect, taken out and handed back, stays exactly when its
source is held and the gateway is the one it had (`own_keeps_iff`). The routing invariant holds of
the route cache entries the formal host keeps (`pathsInv_six`, `pathsInv_learned`,
`pathsInv_routesUnder`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSetters

/-- The formal default gateway names the native one. -/
theorem ipGateway4_eq_iff (g g' : U32) :
    RfcFormIpReading.ipGateway4 g = RfcFormIpReading.ipGateway4 g' ↔ g = g' := by
  constructor
  · intro h
    unfold RfcFormIpReading.ipGateway4 at h
    by_cases z : g = 0#u32 <;> by_cases z' : g' = 0#u32
    · rw [z, z']
    · simp [z, z'] at h
    · simp [z, z'] at h
    · simp only [z, z', ↓reduceIte, Option.some.injEq] at h
      exact UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt g) (u32_lt g') h)
  · rintro rfl; rfl

/-- A list search that finds an element kept by a filter finds it in the filtered list. -/
theorem find_filter (l : List RouteEntry) (p keep : RouteEntry → Bool) (x : RouteEntry)
    (found : l.find? p = some x) (kept : keep x = true) : (l.filter keep).find? p = some x := by
  induction l with
  | nil => cases found
  | cons e rest ih =>
    by_cases hp : p e = true
    · simp only [List.find?_cons, hp] at found
      obtain rfl := Option.some.inj found
      simp [kept, hp]
    · simp only [List.find?_cons, hp] at found
      rw [List.filter_cons]
      split
      · simp only [List.find?_cons, hp]; exact ih found
      · exact ih found

/-- A route cache lookup that finds an entry kept by a filter finds it in the filtered cache. -/
theorem route_filter (st : HostPaths) (keep : RouteEntry → Bool) (k : PathKey) (x : RouteEntry)
    (found : st.route k = some x) (kept : keep x = true) :
    ({ st with routes := st.routes.filter keep } : HostPaths).route k = some x :=
  find_filter st.routes _ keep x found kept

/-- The IPv6 route cache entries alone keep the routing invariant, with no Redirect, under any
IPv4 default gateway. -/
theorem pathsInv_six {c : Config} (g : U32) {redir : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) :
    PathsInv { c with gateway4 := g } none
      { st with routes := st.routes.filter fun e => e.key.ipv6 } := by
  obtain ⟨hf, hpa, hrt, _⟩ := hp
  refine ⟨hf, hpa, fun e he => ?_, fun _ _ _ _ none_ => by cases none_⟩
  have he' := List.mem_filter.mp he
  exact ⟨(hrt e he'.1).1, fun h4 => by rw [he'.2] at h4; cases h4⟩

/-- A Redirect handed in stands under the new gateway exactly when `keep_redirect4` keeps it. -/
theorem stands_iff_keeps (c : Config) (g : U32) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (st : HostPaths)
    (hp : PathsInv { c with gateway4 := g } none st) (r : Redirect4) :
    (RfcFormIpReading.ipTakenRedirect (redirect4Fields r)).Stands
        (hostOf { c with gateway4 := g } e4 e6 g4 g6) st ↔
      Keeps { c with gateway4 := g } e4 none r := by
  have local_ : ∀ a : U32, (hostOf { c with gateway4 := g } e4 e6 g4 g6).local4 (natBytes 4 a.val) =
      (hostOf { c with gateway4 := g } e4 [] [] []).local4 (natBytes 4 a.val) := fun a => by
    rw [hostOf_local4, hostOf_local4]
  have net : (hostOf { c with gateway4 := g } e4 e6 g4 g6).onNet4 (natBytes 4 r.gateway.val) =
      (hostOf { c with gateway4 := g } e4 [] [] []).onNet4 (natBytes 4 r.gateway.val) := by
    rw [IpLayerV4.hostOf_onNet4, IpLayerV4.hostOf_onNet4]
  have remote : direct (hostOf { c with gateway4 := g } e4 e6 g4 g6) false (natBytes 4 r.source.val)
      (natBytes 4 r.destination.val) =
      direct4 (hostOf { c with gateway4 := g } e4 [] [] []) (natBytes 4 r.source.val)
        (natBytes 4 r.destination.val) := by
    simp only [direct]; exact direct4_indep _ e4 e6 g4 g6 _ _
  have hop : ∀ hop : List UInt8,
      FirstHop (hostOf { c with gateway4 := g } e4 e6 g4 g6) st
          ⟨false, natBytes 4 r.source.val, natBytes 4 r.destination.val, r.tos.val⟩ hop ↔
        ∃ y, hop4For { c with gateway4 := g } e4 none r.source r.destination r.tos = some y ∧
          hop = natBytes 4 y.val :=
    IpLayerV4.firstHop4_iff_hop4For _ e4 e6 g4 g6 none st hp r.source r.destination r.tos
  constructor
  · intro stands
    obtain ⟨held, connected, noBroadcast, notHeld, far, ⟨before, isBefore, first⟩⟩ := stands
    change (hostOf _ e4 e6 g4 g6).local4 (natBytes 4 r.source.val) = true at held
    change (hostOf _ e4 e6 g4 g6).onNet4 (natBytes 4 r.gateway.val) = true at connected
    change linkBroadcastHop (hostOf _ e4 e6 g4 g6) false (natBytes 4 r.gateway.val) = false
      at noBroadcast
    change (hostOf _ e4 e6 g4 g6).local4 (natBytes 4 r.gateway.val) = false at notHeld
    change direct (hostOf _ e4 e6 g4 g6) false (natBytes 4 r.source.val)
      (natBytes 4 r.destination.val) = false at far
    change r.router.map (fun hop => natBytes 4 hop.val) = some before at isBefore
    change FirstHop (hostOf _ e4 e6 g4 g6) st
      ⟨false, natBytes 4 r.source.val, natBytes 4 r.destination.val, r.tos.val⟩ before at first
    rw [linkBroadcastHop_hostOf] at noBroadcast
    obtain ⟨y, chosen, rfl⟩ := (hop before).mp first
    cases router : r.router with
    | none => rw [router] at isBefore; cases isBefore
    | some b =>
      rw [router, Option.map_some, Option.some.injEq] at isBefore
      have same : b = y := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt b) (u32_lt y) isBefore)
      subst same
      exact ⟨(local_ _).symm.trans held, net.symm.trans connected, noBroadcast,
        (local_ _).symm.trans notHeld, ⟨b, router, chosen⟩, remote.symm.trans far⟩
  · rintro ⟨held, connected, noBroadcast, notHeld, ⟨b, router, chosen⟩, far⟩
    refine ⟨(local_ _).trans held, net.trans connected, ?_, (local_ _).trans notHeld,
      remote.trans far, ⟨natBytes 4 b.val, ?_, (hop _).mpr ⟨b, chosen, rfl⟩⟩⟩
    · show linkBroadcastHop (hostOf _ e4 e6 g4 g6) false (natBytes 4 r.gateway.val) = false
      rw [linkBroadcastHop_hostOf]; exact noBroadcast
    · show r.router.map (fun hop => natBytes 4 hop.val) = some (natBytes 4 b.val)
      rw [router]; rfl

/-- The host's own Redirect, taken out and handed back after the gateway became `g`, stays exactly
when its source is held and `g` is the gateway the host had. -/
theorem own_keeps_iff (c : Config) (g : U32) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32)
    (g6 : List U128) (rs rd : U32) (rt : U8) (rg : U32) (configured : c.gateway4 ≠ 0#u32)
    (gatewayOk : bcastHop4 e4 c.gateway4 = false) (redirOk : bcastHop4 e4 rg = false)
    (connected : (hostOf c e4 e6 g4 g6).onNet4 (natBytes 4 rg.val) = true)
    (another : e4.all (fun e => decide (e.address ≠ rg)) = true)
    (far : direct4 (hostOf c e4 [] [] []) (natBytes 4 rs.val) (natBytes 4 rd.val) = false) :
    Keeps { c with gateway4 := g } e4 none
        { source := rs, destination := rd, tos := rt, gateway := rg,
          router := hop4For c e4 none rs rd rt } ↔
      (hostOf c e4 [] [] []).local4 (natBytes 4 rs.val) = true ∧ g = c.gateway4 := by
  have farNew : direct4 (hostOf { c with gateway4 := g } e4 [] [] []) (natBytes 4 rs.val)
      (natBytes 4 rd.val) = false := by rw [direct4_gateway4]; exact far
  have before : hop4For c e4 none rs rd rt = some c.gateway4 := by
    unfold hop4For gatewayHop4
    simp [far, configured, gatewayOk]
  have netNew : (hostOf { c with gateway4 := g } e4 [] [] []).onNet4 (natBytes 4 rg.val) = true := by
    rw [IpLayerV4.hostOf_onNet4]; rw [IpLayerV4.hostOf_onNet4] at connected; exact connected
  have notHeld : (hostOf { c with gateway4 := g } e4 [] [] []).local4 (natBytes 4 rg.val) = false := by
    rw [hostOf_local4]
    refine List.any_eq_false.mpr fun e member same => ?_
    have differs := of_decide_eq_true (List.all_eq_true.mp another e member)
    exact differs (UScalar.eq_of_val_eq
      (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (beq_iff_eq.mp same).symm))
  have localSame : (hostOf { c with gateway4 := g } e4 [] [] []).local4 (natBytes 4 rs.val) =
      (hostOf c e4 [] [] []).local4 (natBytes 4 rs.val) := by rw [hostOf_local4, hostOf_local4]
  constructor
  · rintro ⟨held, _, _, _, ⟨b, router, chosen⟩, _⟩
    refine ⟨localSame ▸ held, ?_⟩
    change hop4For c e4 none rs rd rt = some b at router
    rw [before, Option.some.injEq] at router
    subst router
    unfold hop4For gatewayHop4 at chosen
    rw [farNew] at chosen
    by_cases z : g = 0#u32
    · simp [z] at chosen
    · by_cases bc : bcastHop4 e4 g = true
      · simp [z, bc] at chosen
      · simpa [z, bc] using chosen
  · rintro ⟨held, rfl⟩
    refine ⟨localSame.symm ▸ held, netNew, redirOk, notHeld, ⟨c.gateway4, before, ?_⟩, farNew⟩
    unfold hop4For gatewayHop4
    simp [farNew, configured, gatewayOk]

/-- The cache with a kept Redirect's entry first and the IPv6 entries keeps the routing invariant
with that Redirect held. -/
theorem pathsInv_learned {c : Config} (g : U32) (e4 : List Cidr4) {redir : Option (U32 × U32 × U8 × U32)}
    {st : HostPaths} (hp : PathsInv c redir st) (r : Redirect4)
    (keeps : Keeps { c with gateway4 := g } e4 none r) :
    PathsInv { c with gateway4 := g } (some (r.source, r.destination, r.tos, r.gateway))
      { st with routes :=
          ⟨⟨false, natBytes 4 r.source.val, natBytes 4 r.destination.val, r.tos.val⟩,
            natBytes 4 r.gateway.val⟩ :: st.routes.filter fun e => e.key.ipv6 } := by
  obtain ⟨hf, hpa, hrt, _⟩ := hp
  obtain ⟨_, _, _, _, ⟨b, _, chosen⟩, far⟩ := keeps
  have configured : g ≠ 0#u32 := by
    intro z
    unfold hop4For at chosen
    rw [far] at chosen
    simp [z] at chosen
  refine ⟨hf, hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩
  · rcases List.mem_cons.mp he with rfl | later
    · exact ⟨fun h6 => (by cases h6), fun _ => .inl ⟨_, _, _, _, rfl, rfl, rfl⟩⟩
    · have he' := List.mem_filter.mp later
      exact ⟨(hrt e he'.1).1, fun h4 => by rw [he'.2] at h4; cases h4⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    refine ⟨configured, ?_⟩
    unfold HostPaths.route
    simp

/-- The route cache entries the formal host keeps with no Redirect handed in (`routesUnder`) keep
the routing invariant, for a Redirect held after that the old one exactly when its entry is kept. -/
theorem pathsInv_routesUnder {c : Config} (g : U32) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) {redir redir' : Option (U32 × U32 × U8 × U32)} {st : HostPaths}
    (hp : PathsInv c redir st) (same : Bool) (sameEq : same = true → g = c.gateway4)
    (stays : ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → same = true →
      (hostOf { c with gateway4 := g } e4 e6 g4 g6).local4 (natBytes 4 rs.val) = true →
      redir' = redir)
    (fromOld : ∀ rs rd rt rg, redir' = some (rs, rd, rt, rg) → redir = redir' ∧ same = true ∧
      (hostOf { c with gateway4 := g } e4 e6 g4 g6).local4 (natBytes 4 rs.val) = true) :
    PathsInv { c with gateway4 := g } redir'
      { st with routes :=
          Whole.routesUnder (hostOf { c with gateway4 := g } e4 e6 g4 g6) same st.routes } := by
  obtain ⟨hf, hpa, hrt, hred⟩ := hp
  refine ⟨hf, hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩
  · have he' := List.mem_filter.mp he
    refine ⟨(hrt e he'.1).1, fun h4 => ?_⟩
    have kept := he'.2
    rw [h4, Bool.false_or, Bool.and_eq_true] at kept
    rcases (hrt e he'.1).2 h4 with ⟨rs, rd, rt, rg, hr, key, gw⟩ | ⟨configured, gw⟩
    · left
      refine ⟨rs, rd, rt, rg, ?_, key, gw⟩
      rw [stays rs rd rt rg hr kept.1 (by rw [key] at kept; exact kept.2)]
      exact hr
    · right
      rw [sameEq kept.1]
      exact ⟨configured, gw⟩
  · obtain ⟨old, sameTrue, held⟩ := fromOld rs rd rt rg hr
    rw [hr] at old
    obtain ⟨configured, found⟩ := hred rs rd rt rg old
    refine ⟨by rw [sameEq sameTrue]; exact configured, ?_⟩
    exact route_filter st _ _ _ found (by simp [sameTrue, held])

end IpLayerSetters
