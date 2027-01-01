import IpLayer.Lemmas.Setters.Gateway4Host
import IpLayer.Lemmas.Setters.KeepRedirect4
import IpLayer.Lemmas.Setters.Redirect4Fields
import IpLayer.Lemmas.Host.RedirStands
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
theorem stands_iff_keeps (c : Config) (g : U32) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (st : HostPaths)
    (hp : PathsInv { c with gateway4 := g } none st) (r : Redirect4) :
    (RfcFormIpReading.ipTakenRedirect (redirect4Fields r)).Stands
        (hostOf { c with gateway4 := g } e4 e6 g4 g6) st ↔
      Keeps { c with gateway4 := g } e4 r := by
  have local_ : ∀ a : U32, (hostOf { c with gateway4 := g } e4 e6 g4 g6).local4 (natBytes 4 a.val) =
      (hostOf { c with gateway4 := g } e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 a.val) := fun a => by
    rw [hostOf_local4, hostOf_local4]
  have net : (hostOf { c with gateway4 := g } e4 e6 g4 g6).onNet4 (natBytes 4 r.gateway.val) =
      (hostOf { c with gateway4 := g } e4 ⟨[], [], []⟩ [] []).onNet4 (natBytes 4 r.gateway.val) := by
    rw [IpLayerV4.hostOf_onNet4, IpLayerV4.hostOf_onNet4]
  have remote : direct (hostOf { c with gateway4 := g } e4 e6 g4 g6) false (natBytes 4 r.source.val)
      (natBytes 4 r.destination.val) =
      direct4 (hostOf { c with gateway4 := g } e4 ⟨[], [], []⟩ [] []) (natBytes 4 r.source.val)
        (natBytes 4 r.destination.val) := by
    simp only [direct]; exact direct4_indep _ e4 e6 g4 g6 _ _
  have hop : ∀ hop : List UInt8,
      FirstHop (hostOf { c with gateway4 := g } e4 e6 g4 g6) st
          ⟨false, natBytes 4 r.source.val, natBytes 4 r.destination.val, r.tos.val⟩ hop ↔
        ∃ y, hop4For { c with gateway4 := g } e4 none r.source r.destination r.tos = some y ∧
          hop = natBytes 4 y.val :=
    IpLayerV4.firstHop4_iff_hop4For _ e4 e6 g4 g6 none st hp r.source r.destination r.tos
  constructor
  · rintro ⟨held, connected, noBroadcast, notHeld, far, ⟨before, isBefore, first⟩⟩
    obtain ⟨y, chosen, rfl⟩ := (hop before).mp first
    have far' := remote.symm.trans far
    replace chosen := (hop4WithStatic_remote (staticGateway := none) (tos := r.tos) far').symm.trans chosen
    have same : r.router = y := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (Option.some.inj isBefore))
    exact ⟨(local_ _).symm.trans held, net.symm.trans connected, (linkBroadcastHop_hostOf ..).symm.trans noBroadcast,
      (local_ _).symm.trans notHeld, same ▸ chosen, far'⟩
  · rintro ⟨held, connected, noBroadcast, notHeld, gives, far⟩
    exact ⟨(local_ _).trans held, net.trans connected, (linkBroadcastHop_hostOf ..).trans noBroadcast,
      (local_ _).trans notHeld, remote.trans far, ⟨_, rfl, (hop _).mpr
        ⟨r.router, (hop4WithStatic_remote (staticGateway := none) (tos := r.tos) far).trans gives, rfl⟩⟩⟩

/-- The host's own Redirect, taken out and handed back after the gateway became `g`, stays exactly
when its source is held and `g` is the gateway the host had. -/
theorem own_keeps_iff {c : Config} (g : U32) {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {rs rd rg router : U32} (configured : c.gateway4 ≠ 0#u32) (gatewayOk : bcastHop4 e4 c.gateway4 = false)
    (redirOk : bcastHop4 e4 rg = false) (stands : RedirStands c e4 e6 g4 g6 rg router rs rd) (rt : U8) :
    Keeps { c with gateway4 := g } e4 { source := rs, destination := rd, tos := rt, gateway := rg, router } ↔
      (hostOf c e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 rs.val) = true ∧ g = c.gateway4 := by
  constructor
  · exact fun ⟨held, _, _, _, gives, _⟩ =>
      ⟨held, (staticOrDefault4_none_eq_some.mp gives).2.2.symm.trans stands.router⟩
  · rintro ⟨held, rfl⟩
    exact ⟨held, stands.connected, redirOk, stands.another,
      stands.routed configured gatewayOk, stands.remote⟩

/-- The cache with a kept Redirect's entry first and the IPv6 entries keeps the routing invariant
with that Redirect held. -/
theorem pathsInv_learned {c : Config} (g : U32) (e4 : List Cidr4) {redir : Option (U32 × U32 × U8 × U32)}
    {st : HostPaths} (hp : PathsInv c redir st) (r : Redirect4)
    (keeps : Keeps { c with gateway4 := g } e4 r) :
    PathsInv { c with gateway4 := g } (some (r.source, r.destination, r.tos, r.gateway))
      { st with routes :=
          ⟨⟨false, natBytes 4 r.source.val, natBytes 4 r.destination.val, r.tos.val⟩,
            natBytes 4 r.gateway.val, some (natBytes 4 r.router.val)⟩ :: st.routes.filter fun e => e.key.ipv6 } := by
  obtain ⟨hf, hpa, hrt, _⟩ := hp
  obtain ⟨configured, -, isRouter⟩ := staticOrDefault4_none_eq_some.mp keeps.2.2.2.2.1
  rw [isRouter]
  refine ⟨hf, hpa, fun e he => ?_, fun rs rd rt rg hr => ?_⟩
  · rcases List.mem_cons.mp he with rfl | later
    · exact ⟨fun h6 => (by cases h6), fun _ => .inl ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩⟩
    · have he' := List.mem_filter.mp later
      exact ⟨(hrt e he'.1).1, fun h4 => by rw [he'.2] at h4; cases h4⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    refine ⟨configured, ?_⟩
    unfold HostPaths.route
    simp

/-- The route cache entries the formal host keeps with no Redirect handed in (`routesUnder`) keep
the routing invariant, for a Redirect held after that the old one exactly when its entry is kept. -/
theorem pathsInv_routesUnder {c : Config} (g : U32) (e4 : List Cidr4) (e6 : Addresses6)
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
    rcases (hrt e he'.1).2 h4 with ⟨rs, rd, rt, rg, hr, key, gw, instead⟩ | ⟨configured, gw⟩
    · left
      refine ⟨rs, rd, rt, rg, ?_, key, gw, by rw [sameEq kept.1]; exact instead⟩
      rw [stays rs rd rt rg hr kept.1 (by rw [key] at kept; exact kept.2)]
      exact hr
    · right
      rw [sameEq kept.1]
      exact ⟨configured, gw⟩
  · obtain ⟨old, sameTrue, held⟩ := fromOld rs rd rt rg hr
    rw [hr] at old
    obtain ⟨configured, found⟩ := hred rs rd rt rg old
    obtain rfl := sameEq sameTrue
    refine ⟨configured, ?_⟩
    exact route_filter st _ _ _ found (by simp [sameTrue, held])

end IpLayerSetters
