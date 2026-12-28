import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Top.Routed.Paths6

/-! With no static route the first hop of a path is the one of `hop4For`, while a Redirect counts that is in force. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Neither the gateway of a Redirect in force nor the router in whose place it stands is a broadcast address of the
host. -/
def RedirUnicast (e4 : List Cidr4) (redir : Option (U32 × U32 × U8 × U32)) (router : U32) : Prop :=
  ∀ rs rd rt rg, redir = some (rs, rd, rt, rg) → bcastHop4 e4 rg = false ∧ bcastHop4 e4 router = false

theorem redirUnicast_of_host {c : Config} {e4 : List Cidr4} {r4 : List routes.Route4}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (held : s.host.redirect4_set = true →
      RoutedRedirect c e4 r4 s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_gw s.host.redirect4_router) :
    RedirUnicast e4 (redirOf s.host) s.host.redirect4_router := by
  intro rs rd rt rg redirect
  unfold redirOf at redirect
  split_ifs at redirect with enabled
  cases redirect
  exact ⟨(held enabled).gateway, (held enabled).router⟩

variable {c : Config} {redir : Option (U32 × U32 × U8 × U32)} {router : U32} {st : HostPaths}

/-- With no Redirect, or with one in the place of the default router, the clause is `PathsInv`. -/
theorem RoutedPaths.pathsInv {e4 : List Cidr4} (h : RoutedPaths c redir router st)
    (routed : redir = none ∨ staticOrDefault4 c e4 none = some router) : PathsInv c redir st := by
  rcases routed with rfl | routed
  · exact ⟨h.failed, h.learned, fun e he => ⟨h.entries6 e he, fun v4 =>
      .inr ((h.entries4 e he v4).resolve_left fun ⟨_, _, _, _, no, _⟩ => nomatch no)⟩, nofun⟩
  · obtain ⟨some_, -, rfl⟩ := staticOrDefault4_none_eq_some.mp routed
    exact ⟨h.failed, h.learned, fun e he => ⟨h.entries6 e he, h.entries4 e he⟩,
      fun rs rd rt rg held => ⟨some_, h.inForce rs rd rt rg held⟩⟩

/-- A send along the path the native lookup gives keeps the clause; where the lookup gives
nothing, the path has no first hop. -/
theorem RoutedPaths.firstHop4_of (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (h : RoutedPaths c redir router st) (routed : redir = none ∨ staticOrDefault4 c e4 none = some router)
    (src dst : U32) (tos : U8) :
    let k : PathKey := ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
    match hop4For c e4 redir src dst tos with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st k (natBytes 4 y.val) st' ∧
          RoutedPaths c redir router st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st k hop := by
  intro k
  have old := firstHop4_of_hop4For c e4 e6 g4 g6 redir st (h.pathsInv routed) src dst tos
  cases found : hop4For c e4 redir src dst tos with
  | none => rw [found] at old; exact old
  | some y =>
    rw [found] at old
    obtain ⟨first, st', after, kept⟩ := old
    exact ⟨first, st', after, .of_pathsInv kept (routed.imp_right fun is => (staticOrDefault4_none_eq_some.mp is).2.2)⟩

/-- The same for an IPv6 path: `firstHop6` with the cache after the send. -/
theorem RoutedPaths.firstHop6_of (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (h : RoutedPaths c redir router st) (src : List UInt8) (dst : U128) (tos : Nat) :
    match hop6Of c.gateway6 e6 dst with
    | some y =>
      FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ (natBytes 16 y.val) ∧
        ∃ st', CacheAfterSend (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩
          (natBytes 16 y.val) st' ∧ RoutedPaths c redir router st'
    | none => ¬ ∃ hop, FirstHop (hostOf c e4 e6 g4 g6) st ⟨true, src, natBytes 16 dst.val, tos⟩ hop := by
  have first := h.firstHop6 e4 e6 g4 g6 src dst tos
  cases found : hop6Of c.gateway6 e6 dst with
  | none =>
    rw [found] at first; exact first
  | some y =>
    rw [found] at first
    cases here : direct (hostOf c e4 e6 g4 g6) true src (natBytes 16 dst.val) with
    | true =>
      exact ⟨first, st, cacheAfterSend_same fun off => absurd (here.symm.trans off) (by decide), h⟩
    | false =>
      have router : c.gateway6 ≠ 0#u128 ∧ y = c.gateway6 := by
        have off : ¬ (dst.val / 2 ^ 120 = 255 ∨ dst.val / 2 ^ 118 = 1018 ∨
            e6.networks.any (fun cidr => (cidr.address.bv &&& mask6Of cidr.«prefix».val) ==
              (dst.bv &&& mask6Of cidr.«prefix».val)) = true) := fun on => by
          have := (direct6_iff c e4 e6 g4 g6 dst).mpr on
          simp [direct, this] at here
        unfold hop6Of at found
        simp only [off, ↓reduceIte] at found
        split_ifs at found with none
        exact ⟨none, (Option.some.inj found).symm⟩
      obtain ⟨some6, rfl⟩ := router
      refine ⟨first, { st with
          routes := ⟨⟨true, src, natBytes 16 dst.val, tos⟩, natBytes 16 c.gateway6.val, none⟩ :: st.routes },
        cacheAfterSend_put fun _ found => (h.entry6 rfl found).2,
        { failed := h.failed, learned := h.learned
          entries6 := fun e inside v6 => by
            rcases List.mem_cons.mp inside with rfl | old
            · exact ⟨some6, rfl, rfl⟩
            · exact h.entries6 e old v6
          entries4 := fun e inside v4 => by
            rcases List.mem_cons.mp inside with rfl | old
            · cases v4
            · exact h.entries4 e old v4
          inForce := fun rs rd rt rg redirect => by
            have kept := h.inForce rs rd rt rg redirect
            simpa [HostPaths.route] using kept }⟩

end IpLayerTop
