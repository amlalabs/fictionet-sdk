import IpLayer.Lemmas.Setters.Gateway4Routes
import IpLayer.Lemmas.Host.RedirStands
import IpLayer.Inv.IpInv

/-! # The host after `take_redirect4` and `keep_redirect4` under a new IPv4 default gateway

`Ip::set_gateway4` takes the host's Redirect out, writes the gateway and puts back a Redirect. The
host it leaves (`Gateway4Kept`) differs from the old one only in its configuration's gateway, the
last IPv4 route, and the Redirect held; the Redirect held is one the routing invariant names, and
it stands under the new gateway. The route cache entries the formal host keeps are those of
`Whole.RoutesSet4`: with no Redirect handed in (`gateway4_own`), and with one (`gateway4_learned`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host `kept` that `take_redirect4` and `keep_redirect4` leave once the IPv4 default gateway
of `c` became `g`, with the route cache entries `routes`. -/
structure Gateway4Kept (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32)
    (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (g : U32)
    (kept : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (routes : List RouteEntry) : Prop where
  shape : ∃ src dst tos set gw, kept = { s.host with
    config := { c with gateway4 := g }
    last4 := (0#u32, none)
    last4_until := core.num.U64.MAX
    redirect4_src := src
    redirect4_dst := dst
    redirect4_tos := tos
    redirect4_set := set
    redirect4_gw := gw }
  paths : PathsInv { c with gateway4 := g } (redirOf kept) { q.paths with routes := routes }
  redirGateway : kept.redirect4_set = true →
    bcastHop4 e4 g = false ∧ bcastHop4 e4 kept.redirect4_gw = false
  redirStands : kept.redirect4_set = true →
    (hostOf { c with gateway4 := g } e4 e6 g4 g6).onNet4 (natBytes 4 kept.redirect4_gw.val) = true ∧
    e4.all (fun e => decide (e.address ≠ kept.redirect4_gw)) = true ∧
    direct4 (hostOf { c with gateway4 := g } e4 ⟨[], []⟩ [] []) (natBytes 4 kept.redirect4_src.val)
      (natBytes 4 kept.redirect4_dst.val) = false

/-- A first hop through the default gateway on a remote path names no broadcast address. -/
theorem gateway_ok_of_hop (c : Config) (e4 : List Cidr4) (src dst : U32) (tos : U8) (b : U32)
    (chosen : hop4For c e4 none src dst tos = some b)
    (far : direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = false) :
    bcastHop4 e4 c.gateway4 = false := by
  unfold hop4For gatewayHop4 at chosen
  rw [far] at chosen
  by_cases z : c.gateway4 = 0#u32
  · simp [z] at chosen
  · cases bc : bcastHop4 e4 c.gateway4 with
    | false => rfl
    | true => simp [z, bc] at chosen

/-- A held Redirect read off the host. -/
theorem redirOf_set {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (set : h.redirect4_set = true) :
    redirOf h = some (h.redirect4_src, h.redirect4_dst, h.redirect4_tos, h.redirect4_gw) := by
  simp [redirOf, set]

/-- No Redirect held, read off the host. -/
theorem redirOf_unset {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (unset : h.redirect4_set = false) :
    redirOf h = none := by
  simp [redirOf, unset]

/-- With no Redirect handed in, the host's own one stays exactly when the formal host keeps its
route cache entry (`Whole.routesUnder`). -/
theorem gateway4_own (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (now : U64) (g : U32) :
    ∃ own h kept,
      Host.take_redirect4 mem s.host now = ok (own, h) ∧
      Host.keep_redirect4 mem
        { h with
            config := { h.config with gateway4 := g }
            last4 := (0#u32, none)
            last4_until := core.num.U64.MAX } now own = ok kept ∧
      Gateway4Kept c e4 e6 g4 g6 s q g kept
        (Whole.routesUnder (hostOf { c with gateway4 := g } e4 e6 g4 g6)
          (decide (RfcFormIpReading.ipGateway4 g = q.gateway4)) q.paths.routes) := by
  obtain ⟨s4, read, fits, same⟩ := hinv.addr4
  have laws := hinv.memLaws
  have empty := hinv.routes4Empty
  have hc := hinv.cfgEq
  have sameEq : decide (RfcFormIpReading.ipGateway4 g = q.gateway4) = true → g = c.gateway4 := by
    intro h
    rw [hinv.gateway4] at h
    exact (ipGateway4_eq_iff g c.gateway4).mp (of_decide_eq_true h)
  have take := take_redirect4_eq mem laws s.host read fits same empty now
  cases set : s.host.redirect4_set with
  | false =>
    rw [set] at take
    simp only [Bool.false_eq_true, ↓reduceIte] at take
    refine ⟨none, s.host, _, take, rfl, ?_⟩
    have unset := redirOf_unset set
    refine
      { shape := ⟨s.host.redirect4_src, s.host.redirect4_dst, s.host.redirect4_tos,
          s.host.redirect4_set, s.host.redirect4_gw, by rw [hc]⟩
        paths := ?_
        redirGateway := fun h => by simp [set] at h
        redirStands := fun h => by simp [set] at h }
    have old := hinv.paths
    rw [unset] at old
    exact pathsInv_routesUnder g e4 e6 g4 g6 old _ sameEq
      (fun _ _ _ _ none_ => by cases none_) (fun _ _ _ _ h => by simp [redirOf, set] at h)
  | true =>
    rw [set] at take
    simp only [↓reduceIte] at take
    subst hc
    have rr := redirOf_set set
    have configured := (hinv.paths.2.2.2 _ _ _ _ rr).1
    obtain ⟨gatewayOk, redirOk⟩ := hinv.redirGateway set
    obtain ⟨connected, another, far⟩ := hinv.redirStands set
    have iff := own_keeps_iff s.host.config g e4 e6 g4 g6 _ _ s.host.redirect4_tos _ configured
      gatewayOk redirOk connected another far
    obtain ⟨kept, run, choice⟩ := keep_redirect4_some mem laws
      { s.host with
          redirect4_set := false
          config := { s.host.config with gateway4 := g }
          last4 := (0#u32, none)
          last4_until := core.num.U64.MAX } read fits same empty now
      { source := s.host.redirect4_src, destination := s.host.redirect4_dst,
        tos := s.host.redirect4_tos, gateway := s.host.redirect4_gw,
        router := hop4For s.host.config e4 none s.host.redirect4_src s.host.redirect4_dst
          s.host.redirect4_tos }
    refine ⟨_, _, kept, take, run, ?_⟩
    have local_ : (hostOf { s.host.config with gateway4 := g } e4 e6 g4 g6).local4
        (natBytes 4 s.host.redirect4_src.val) =
        (hostOf s.host.config e4 ⟨[], []⟩ [] []).local4 (natBytes 4 s.host.redirect4_src.val) := by
      rw [hostOf_local4, hostOf_local4]
    rcases choice with ⟨keeps, keptEq⟩ | ⟨notKeeps, keptEq⟩
    · obtain ⟨held, gEq⟩ := iff.mp keeps
      have keptRedir : redirOf kept = redirOf s.host := by
        rw [keptEq, rr]; simp [redirOf]
      refine
        { shape := ⟨_, _, _, true, _, by rw [keptEq]⟩
          paths := ?_
          redirGateway := fun _ => by rw [keptEq]; exact ⟨by rw [gEq]; exact gatewayOk, redirOk⟩
          redirStands := fun _ => by
            rw [keptEq]
            refine ⟨?_, another, by rw [direct4_gateway4]; exact far⟩
            rw [IpLayerV4.hostOf_onNet4]
            rw [IpLayerV4.hostOf_onNet4] at connected
            exact connected }
      rw [keptRedir]
      refine pathsInv_routesUnder g e4 e6 g4 g6 hinv.paths _ sameEq
        (fun _ _ _ _ _ _ _ => rfl) (fun rs rd rt rg hr => ⟨rfl, ?_⟩)
      rw [rr, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      exact ⟨decide_eq_true (by rw [hinv.gateway4, gEq]), local_.trans held⟩
    · have none_ : redirOf kept = none := by rw [keptEq]; exact redirOf_unset rfl
      refine
        { shape := ⟨_, _, _, false, _, by rw [keptEq]⟩
          paths := ?_
          redirGateway := fun h => by rw [keptEq] at h; cases h
          redirStands := fun h => by rw [keptEq] at h; cases h }
      rw [none_]
      refine pathsInv_routesUnder g e4 e6 g4 g6 hinv.paths _ sameEq
        (fun rs rd rt rg hr sameTrue held => ?_) (fun _ _ _ _ h => by cases h)
      rw [rr, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      exact absurd (iff.mpr ⟨local_.symm.trans held, sameEq sameTrue⟩) notKeeps

/-- With a Redirect `r` handed in, the host's own one is dropped, and `r` stays exactly when it
stands under the new gateway (`Whole.RoutesSet4`). -/
theorem gateway4_learned (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {c : Config}
    {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    (hinv : IpInv mem c e4 e6 g4 g6 s q) (now : U64) (g : U32) (r : Redirect4) :
    ∃ own h kept routes,
      Host.take_redirect4 mem s.host now = ok (own, h) ∧
      Host.keep_redirect4 mem
        { h with
            config := { h.config with gateway4 := g }
            last4 := (0#u32, none)
            last4_until := core.num.U64.MAX } now (some r) = ok kept ∧
      Gateway4Kept c e4 e6 g4 g6 s q g kept routes ∧
      Whole.RoutesSet4 (hostOf { c with gateway4 := g } e4 e6 g4 g6) q
        (RfcFormIpReading.ipGateway4 g)
        (some (RfcFormIpReading.ipTakenRedirect (redirect4Fields r))) routes := by
  obtain ⟨s4, read, fits, same⟩ := hinv.addr4
  have laws := hinv.memLaws
  have empty := hinv.routes4Empty
  have hc := hinv.cfgEq
  subst hc
  have take := take_redirect4_eq mem laws s.host read fits same empty now
  obtain ⟨own, takeEq⟩ : ∃ own, Host.take_redirect4 mem s.host now =
      ok (own, { s.host with redirect4_set := false }) := by
    cases set : s.host.redirect4_set with
    | true =>
      rw [set] at take
      simp only [↓reduceIte] at take
      exact ⟨_, take⟩
    | false =>
      rw [set] at take
      simp only [Bool.false_eq_true, ↓reduceIte] at take
      refine ⟨none, take.trans ?_⟩
      rw [← set]
  obtain ⟨kept, run, choice⟩ := keep_redirect4_some mem laws
    { s.host with
        redirect4_set := false
        config := { s.host.config with gateway4 := g }
        last4 := (0#u32, none)
        last4_until := core.num.U64.MAX } read fits same empty now r
  have six := pathsInv_six g hinv.paths
  have stands := stands_iff_keeps s.host.config g e4 e6 g4 g6 _ six r
  rcases choice with ⟨keeps, keptEq⟩ | ⟨notKeeps, keptEq⟩
  · have keeps' : Keeps { s.host.config with gateway4 := g } e4 none r := keeps
    obtain ⟨_, net, bc, notHeld, ⟨b, _, chosen⟩, far⟩ := keeps'
    refine ⟨_, _, kept,
      ⟨⟨false, natBytes 4 r.source.val, natBytes 4 r.destination.val, r.tos.val⟩,
        natBytes 4 r.gateway.val⟩ :: q.paths.routes.filter fun e => e.key.ipv6,
      takeEq, run, ?_, ?_⟩
    · refine
        { shape := ⟨r.source, r.destination, r.tos, true, r.gateway, by rw [keptEq]⟩
          paths := ?_
          redirGateway := fun _ => by
            rw [keptEq]
            exact ⟨gateway_ok_of_hop _ e4 _ _ _ b chosen far, bc⟩
          redirStands := fun _ => by
            rw [keptEq]
            refine redirStands_of_checks _ e4 e6 g4 g6 r.gateway r.source r.destination ?_ ?_ far
            · rw [IpLayerV4.hostOf_onNet4]
              rw [IpLayerV4.hostOf_onNet4] at net
              exact net
            · rw [hostOf_local4]
              rw [hostOf_local4] at notHeld
              exact notHeld }
      have learned : redirOf kept = some (r.source, r.destination, r.tos, r.gateway) := by
        rw [keptEq]; simp [redirOf]
      rw [learned]
      exact pathsInv_learned g e4 hinv.paths r keeps
    · unfold Whole.RoutesSet4
      exact .inl ⟨stands.mpr keeps, rfl⟩
  · refine ⟨_, _, kept, q.paths.routes.filter fun e => e.key.ipv6, takeEq, run, ?_, ?_⟩
    · have none_ : redirOf kept = none := by rw [keptEq]; exact redirOf_unset rfl
      refine
        { shape := ⟨_, _, _, false, _, by rw [keptEq]⟩
          paths := by rw [none_]; exact six
          redirGateway := fun h => by rw [keptEq] at h; cases h
          redirStands := fun h => by rw [keptEq] at h; cases h }
    · unfold Whole.RoutesSet4
      exact .inr ⟨fun st => notKeeps (stands.mp st), rfl⟩

end IpLayerSetters
