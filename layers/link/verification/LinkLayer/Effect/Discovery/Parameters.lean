import LinkLayer.Effect.MarkFree.Base

/-! # `discovery.Link.parameters`: the link's variables and its default router -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- The parameters read are the link's MTU, its hop limit and the router `default_router` picks. -/
theorem parameters_effect (s : Link M A N O N6 R6 D6 Ow OU) (p : fictionet_interface_packets.LinkParameters) :
    discovery.Link.parameters mem s = ok p ↔
      nd.Nd.default_router mem s.nd = ok p.router ∧ p.link_mtu = s.nd.link_mtu ∧
        p.cur_hop_limit = s.nd.cur_hop_limit := by
  unfold discovery.Link.parameters
  constructor
  · intro run
    obtain ⟨router, chosen, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact ⟨chosen, rfl, rfl⟩
  · obtain ⟨_, _, _⟩ := p
    rintro ⟨chosen, rfl, rfl⟩
    rw [chosen, Std.bind_ok]

theorem parameters_run {s : Link M A N O N6 R6 D6 Ow OU} {router : U128}
    (chosen : nd.Nd.default_router mem s.nd = ok router) :
    discovery.Link.parameters mem s =
      ok { link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router } :=
  (parameters_effect mem _ _).mpr ⟨chosen, rfl, rfl⟩

/-- Only the ND state is read. -/
theorem parameters_same {s s' : Link M A N O N6 R6 D6 Ow OU} (same : s'.nd = s.nd) :
    discovery.Link.parameters mem s' = discovery.Link.parameters mem s := by
  unfold discovery.Link.parameters
  rw [same]

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.parameters` on the link: it reads no deferral mark. -/
def parametersN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) :
    Result fictionet_interface_packets.LinkParameters :=
  discovery.Link.parameters mem self

/-- `discovery.Link.parameters` is mark-free. -/
theorem parameters_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) :
    discovery.Link.parameters mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) =
      parametersN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) :=
  LinkEffect.parameters_same mem rfl

end LinkMarkFree
