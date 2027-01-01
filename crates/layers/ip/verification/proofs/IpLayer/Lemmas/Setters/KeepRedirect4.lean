import IpLayer.Lemmas.Host.StaticRouteSelection
import FictionetLayerIp.Groups.Host_keep_redirect4
import FictionetLayerIp.Groups.Host_take_redirect4
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.Host.SendsFrom4
import IpLayer.Top.Routes.HeldAddress4

/-! # `Host::take_redirect4` and `Host::keep_redirect4`

With no static route, `take_redirect4` hands out the Redirect the host holds if its router is the default one,
and holds none after (`take_redirect4_eq`); `keep_redirect4` holds a
Redirect handed in exactly when its checks pass (`Keeps`, `keep_redirect4_some`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The checks `keep_redirect4` makes of a Redirect `r`, on the configuration `c`, the IPv4
addresses `e4`: its source is an address the host holds, its gateway is on a connected network, no broadcast
address and no address of the host, the default route gives the router in whose place it stands, and the path is off
the connected networks. -/
def Keeps (c : Config) (e4 : List Cidr4) (r : Redirect4) : Prop :=
  (hostOf c e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 r.source.val) = true ∧
  (hostOf c e4 ⟨[], [], []⟩ [] []).onNet4 (natBytes 4 r.gateway.val) = true ∧
  bcastHop4 e4 r.gateway = false ∧
  (hostOf c e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 r.gateway.val) = false ∧
  staticOrDefault4 c e4 none = some r.router ∧
  direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 r.source.val) (natBytes 4 r.destination.val) = false

/-- With no static route, the host sends from an address exactly when it holds it. -/
theorem sends_from4_held (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4} {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize) (a : U32) :
    Host.sends_from4 mem h a = ok ((hostOf h.config e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 a.val)) :=
  (IpLayerSendsFrom.sends_from4_untaken mem h read fits a
    (IpLayerNoRoutes.any_ip_ours4_noRoutes laws empty a)).trans
    (IpLayerRoutes.holds4_local mem h read fits same h.config ⟨[], [], []⟩ [] [] a)

/-- `take_redirect4` on a host that holds no Redirect hands out none. -/
theorem take_redirect4_unset (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (unset : h.redirect4_set = false) :
    Host.take_redirect4 mem h now = ok (none, h) := by
  unfold Host.take_redirect4
  rw [unset]
  rfl

/-- `take_redirect4` hands out the Redirect held if the default route gives its router. -/
theorem take_redirect4_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4} {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize) (now : U64) :
    Host.take_redirect4 mem h now = ok (if h.redirect4_set then
      (if staticOrDefault4 h.config e4 none = some h.redirect4_router then
          some { source := h.redirect4_src, destination := h.redirect4_dst, tos := h.redirect4_tos,
                 gateway := h.redirect4_gw, router := h.redirect4_router }
        else none, { h with redirect4_set := false })
      else (none, h)) := by
  have routed := routes4_by_run (route4_at_default mem { h with redirect4_set := false } read fits empty
    h.redirect4_dst now) h.redirect4_router
  rw [same] at routed
  unfold Host.take_redirect4
  cases h.redirect4_set with
  | false => rfl
  | true =>
    simp only [↓reduceIte, routed, bind_ok]
    by_cases gives : staticOrDefault4 h.config e4 none = some h.redirect4_router <;> simp [gives]

/-- `keep_redirect4` holds a Redirect handed in exactly when its checks pass (`Keeps`). -/
theorem keep_redirect4_some (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (laws : MemLaws mem) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4}
    {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize) (now : U64) (r : Redirect4) :
    ∃ out, Host.keep_redirect4 mem h now (some r) = ok out ∧
      ((Keeps h.config e4 r ∧
          out = { h with redirect4_src := r.source, redirect4_dst := r.destination,
                         redirect4_tos := r.tos, redirect4_set := true,
                         redirect4_gw := r.gateway, redirect4_router := r.router }) ∨
        (¬ Keeps h.config e4 r ∧ out = h)) := by
  have sends := sends_from4_held mem laws h read fits same empty
  obtain ⟨b1, run1, is1⟩ := IpLayerRoutes.ok_of_spec
    (IpLayerV4.on_arrival_net_spec mem h.config e4 ⟨[], [], []⟩ [] [] h s4 read fits same r.gateway)
  obtain ⟨b2, run2, is2⟩ := IpLayerRoutes.ok_of_spec (broadcast_hop4_spec mem h s4 read fits r.gateway)
  rw [same] at is2
  have run3 := routes4_by_run (route4_at_default mem h read fits empty r.destination now) r.router
  rw [same] at run3
  obtain ⟨b4, run4, is4⟩ := IpLayerRoutes.ok_of_spec (is_direct4_spec mem h ⟨[], [], []⟩ [] [] s4 read fits
    r.source r.destination (IpLayerNoRoutes.ownSource4_noRoutes laws empty _))
  rw [same] at is4
  unfold Host.keep_redirect4
  dsimp only
  rw [sends r.source, bind_ok]
  cases src : (hostOf h.config e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 r.source.val) with
  | false =>
    refine ⟨h, rfl, .inr ⟨fun k => ?_, rfl⟩⟩
    rw [k.1] at src; cases src
  | true =>
  simp only [↓reduceIte]
  rw [run1, bind_ok]
  cases b1 with
  | false =>
    refine ⟨h, rfl, .inr ⟨fun k => ?_, rfl⟩⟩
    rw [k.2.1] at is1; cases is1
  | true =>
  simp only [↓reduceIte]
  rw [run2, bind_ok]
  cases b2 with
  | true =>
    refine ⟨h, rfl, .inr ⟨fun k => ?_, rfl⟩⟩
    rw [k.2.2.1] at is2; cases is2
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [sends r.gateway, bind_ok]
  cases gw : (hostOf h.config e4 ⟨[], [], []⟩ [] []).local4 (natBytes 4 r.gateway.val) with
  | true =>
    refine ⟨h, rfl, .inr ⟨fun k => ?_, rfl⟩⟩
    rw [k.2.2.2.1] at gw; cases gw
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [run3, bind_ok]
  by_cases gives : staticOrDefault4 h.config e4 none = some r.router
  · simp only [gives, decide_true, ↓reduceIte]
    rw [run4, bind_ok]
    cases b4 with
    | false => exact ⟨_, rfl, .inl ⟨⟨src, is1.symm, is2.symm, gw, gives, is4.symm⟩, rfl⟩⟩
    | true =>
      refine ⟨h, rfl, .inr ⟨fun k => ?_, rfl⟩⟩
      rw [k.2.2.2.2.2] at is4; cases is4
  · exact ⟨h, by simp [gives], .inr ⟨fun k => gives k.2.2.2.2.1, rfl⟩⟩

end IpLayerSetters
