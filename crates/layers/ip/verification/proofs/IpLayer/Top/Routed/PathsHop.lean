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

end IpLayerTop
