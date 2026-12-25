import IpLayer.Lemmas.Host.StaticRouteSelection
import FictionetLayerIp.Groups.Host_keep_redirect4
import FictionetLayerIp.Groups.Host_take_redirect4
import IpLayer.Lemmas.V4.Base.SpecDestChoice
import IpLayer.Lemmas.Host.NoRoutes
import IpLayer.Lemmas.Host.SendsFrom4
import IpLayer.Top.Routes.HeldAddress4

/-! # `Host::take_redirect4` and `Host::keep_redirect4`

With no static route, `take_redirect4` hands out the Redirect the host holds, with the first hop
its path has without it, and holds none after (`take_redirect4_eq`); `keep_redirect4` holds a
Redirect handed in exactly when its checks pass (`Keeps`, `keep_redirect4_some`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerSetters

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The checks `keep_redirect4` makes of a Redirect `r`, on the configuration `c`, the IPv4
addresses `e4` and the Redirect held `redir`: its source is an address the host holds, its gateway
is on a connected network, no broadcast address and no address of the host, the first hop its path
has is the one it had before, and the path is off the connected networks. -/
def Keeps (c : Config) (e4 : List Cidr4) (redir : Option (U32 × U32 × U8 × U32)) (r : Redirect4) :
    Prop :=
  (hostOf c e4 ⟨[], []⟩ [] []).local4 (natBytes 4 r.source.val) = true ∧
  (hostOf c e4 ⟨[], []⟩ [] []).onNet4 (natBytes 4 r.gateway.val) = true ∧
  bcastHop4 e4 r.gateway = false ∧
  (hostOf c e4 ⟨[], []⟩ [] []).local4 (natBytes 4 r.gateway.val) = false ∧
  (∃ b, r.router = some b ∧ hop4For c e4 redir r.source r.destination r.tos = some b) ∧
  direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 r.source.val) (natBytes 4 r.destination.val) = false

/-- With no static route, the host sends from an address exactly when it holds it. -/
theorem sends_from4_held (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4} {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize) (a : U32) :
    Host.sends_from4 mem h a = ok ((hostOf h.config e4 ⟨[], []⟩ [] []).local4 (natBytes 4 a.val)) :=
  (IpLayerSendsFrom.sends_from4_untaken mem h read fits a
    (IpLayerNoRoutes.any_ip_ours4_noRoutes laws empty a)).trans
    (IpLayerRoutes.holds4_local mem h read fits same h.config ⟨[], []⟩ [] [] a)

/-- `take_redirect4` on a host that holds no Redirect hands out none. -/
theorem take_redirect4_unset (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (unset : h.redirect4_set = false) :
    Host.take_redirect4 mem h now = ok (none, h) := by
  unfold Host.take_redirect4
  rw [unset]
  rfl

/-- `take_redirect4` hands out the Redirect held, with the first hop its path has without it. -/
theorem take_redirect4_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (laws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4} {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize) (now : U64) :
    Host.take_redirect4 mem h now = ok (if h.redirect4_set then
      (some { source := h.redirect4_src, destination := h.redirect4_dst, tos := h.redirect4_tos,
              gateway := h.redirect4_gw,
              router := hop4For h.config e4 none h.redirect4_src h.redirect4_dst h.redirect4_tos },
        { h with redirect4_set := false })
      else (none, h)) := by
  unfold Host.take_redirect4
  cases set : h.redirect4_set with
  | false => rfl
  | true =>
    obtain ⟨o, run, chosen⟩ := IpLayerRoutes.ok_of_spec
      (next_hop4_for_at_spec mem { h with redirect4_set := false } s4 read fits empty
        h.redirect4_src h.redirect4_dst h.redirect4_tos now
        (IpLayerNoRoutes.ownSource4_noRoutes laws (h := { h with redirect4_set := false }) empty _))
    have none_ : redirOf { h with redirect4_set := false } = none := by simp [redirOf]
    rw [none_] at chosen
    simp only [↓reduceIte]
    rw [run, bind_ok, chosen]
    rw [same]

/-- `keep_redirect4` holds a Redirect handed in exactly when its checks pass (`Keeps`). -/
theorem keep_redirect4_some (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (laws : MemLaws mem) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {e4 : List Cidr4}
    {s4 : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok s4)
    (fits : h.v4_len.val ≤ s4.length) (same : s4.val.take h.v4_len.val = e4)
    (empty : h.routes4_len = 0#usize) (now : U64) (r : Redirect4) :
    ∃ out, Host.keep_redirect4 mem h now (some r) = ok out ∧
      ((Keeps h.config e4 (redirOf h) r ∧
          out = { h with redirect4_src := r.source, redirect4_dst := r.destination,
                         redirect4_tos := r.tos, redirect4_set := true,
                         redirect4_gw := r.gateway }) ∨
        (¬ Keeps h.config e4 (redirOf h) r ∧ out = h)) := by
  have sends := sends_from4_held mem laws h read fits same empty
  obtain ⟨b1, run1, is1⟩ := IpLayerRoutes.ok_of_spec
    (IpLayerV4.on_arrival_net_spec mem h.config e4 ⟨[], []⟩ [] [] h s4 read fits same r.gateway)
  obtain ⟨b2, run2, is2⟩ := IpLayerRoutes.ok_of_spec (broadcast_hop4_spec mem h s4 read fits r.gateway)
  rw [same] at is2
  obtain ⟨o, run3, is3⟩ := IpLayerRoutes.ok_of_spec (next_hop4_for_at_spec mem h s4 read fits empty
    r.source r.destination r.tos now (IpLayerNoRoutes.ownSource4_noRoutes laws empty _))
  rw [same] at is3
  obtain ⟨b4, run4, is4⟩ := IpLayerRoutes.ok_of_spec (is_direct4_spec mem h ⟨[], []⟩ [] [] s4 read fits
    r.source r.destination (IpLayerNoRoutes.ownSource4_noRoutes laws empty _))
  rw [same] at is4
  unfold Host.keep_redirect4
  dsimp only
  rw [sends r.source, bind_ok]
  cases src : (hostOf h.config e4 ⟨[], []⟩ [] []).local4 (natBytes 4 r.source.val) with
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
  cases gw : (hostOf h.config e4 ⟨[], []⟩ [] []).local4 (natBytes 4 r.gateway.val) with
  | true =>
    refine ⟨h, rfl, .inr ⟨fun k => ?_, rfl⟩⟩
    rw [k.2.2.2.1] at gw; cases gw
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [run3, bind_ok]
  cases before : r.router with
  | none =>
    refine ⟨h, by simp, .inr ⟨fun k => ?_, rfl⟩⟩
    obtain ⟨b, hb, _⟩ := k.2.2.2.2.1
    rw [before] at hb; cases hb
  | some b =>
  cases o with
  | none =>
    refine ⟨h, by simp, .inr ⟨fun k => ?_, rfl⟩⟩
    obtain ⟨b', _, hb'⟩ := k.2.2.2.2.1
    rw [← is3] at hb'; cases hb'
  | some a =>
  by_cases eq : b = a
  · subst eq
    simp only [↓reduceIte]
    rw [run4, bind_ok]
    cases b4 with
    | false =>
      refine ⟨_, by simp, .inl ⟨⟨src, ?_, is2.symm, gw, ⟨b, before, is3.symm⟩, is4.symm⟩, rfl⟩⟩
      rw [is1]
    | true =>
      refine ⟨h, by simp, .inr ⟨fun k => ?_, rfl⟩⟩
      rw [k.2.2.2.2.2] at is4; cases is4
  · refine ⟨h, by simp [eq], .inr ⟨fun k => ?_, rfl⟩⟩
    obtain ⟨b', hb, hb'⟩ := k.2.2.2.2.1
    rw [before] at hb
    cases hb
    rw [← is3] at hb'
    exact eq (Option.some.inj hb').symm

end IpLayerSetters
