import LinkLayer.Effect.Discovery.Parameters
import LinkLayer.Effect.OweUp

/-! # `discovery.Link.owe_parameters`: IP is owed a report of the link's parameters

The router reported is remembered as told when the report found a place, and
`nd.PARAMETERS_UNTOLD` when it found none. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type _} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- `OweParameters mem s s'`: `owe_parameters` on `s` leaves `s'`. -/
inductive OweParameters (s : Link M A N O N6 R6 D6 Ow OU) : Link M A N O N6 R6 D6 Ow OU → Prop
  /-- As many notices wait as the link may hold: the parameters are untold. -/
  | full {p : fictionet_interface_packets.LinkParameters}
      (read : discovery.Link.parameters mem s = ok p)
      (full : s.upward_notices.val ≤ s.owed_up_len.val) :
      OweParameters s { s with nd := { s.nd with router_told := nd.PARAMETERS_UNTOLD } }
  /-- The report is queued, and its router is the one IP was told of. -/
  | told {p : fictionet_interface_packets.LinkParameters} {q : Link M A N O N6 R6 D6 Ow OU}
      (read : discovery.Link.parameters mem s = ok p)
      (queued : QueueUp mem s (.Parameters p) s.upward_notices true q) :
      OweParameters s { q with nd := { q.nd with router_told := p.router } }

theorem owe_parameters_effect (s s' : Link M A N O N6 R6 D6 Ow OU) :
    discovery.Link.owe_parameters mem s = ok s' ↔ OweParameters mem s s' := by
  unfold discovery.Link.owe_parameters
  constructor
  · intro run
    obtain ⟨p, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨accepted, q⟩, owe, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have queued := (owe_up_effect mem _ _ _ _).mp owe
    cases accepted with
    | true =>
      obtain rfl := Library.ok_inj run
      exact .told read queued
    | false =>
      obtain rfl := Library.ok_inj run
      cases queued with
      | full full => exact .full read full
  · intro effect
    cases effect with
    | full read full =>
      rw [read, Std.bind_ok, (owe_up_effect mem _ _ _ _).mpr (.full full), Std.bind_ok]
      rfl
    | told read queued =>
      rw [read, Std.bind_ok, (owe_up_effect mem _ _ _ _).mpr queued, Std.bind_ok]
      rfl

/-- The run, from the router picked and the answer of `owe_up`. -/
theorem owe_parameters_run {s q : Link M A N O N6 R6 D6 Ow OU} {router : U128} {accepted : Bool}
    (chosen : nd.Nd.default_router mem s.nd = ok router)
    (owe : Link.owe_up mem s (.Parameters {
      link_mtu := s.nd.link_mtu, cur_hop_limit := s.nd.cur_hop_limit, router := router }) =
        ok (accepted, q)) :
    discovery.Link.owe_parameters mem s =
      ok { q with nd := { q.nd with router_told := if accepted then router else nd.PARAMETERS_UNTOLD } } := by
  have read := parameters_run mem chosen
  have queued := (owe_up_effect mem _ _ _ _).mp owe
  refine (owe_parameters_effect mem _ _).mpr ?_
  cases accepted with
  | true => exact .told read queued
  | false =>
    cases queued with
    | full full => exact .full read full

/-- Only the router told and the upward queue change. -/
theorem owe_parameters_frame {s s' : Link M A N O N6 R6 D6 Ow OU}
    (run : discovery.Link.owe_parameters mem s = ok s') :
    s' = { s with
      nd := { s.nd with router_told := s'.nd.router_told }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } := by
  cases (owe_parameters_effect mem s s').mp run with
  | full => rfl
  | told read queued => cases queued; rfl

theorem owe_parameters_keeps_parts {M A N O N6 R6 D6 Ow OU : Type}
    (mem : memory.Memory M A N O N6 R6 D6 Ow OU) {s s' : Link M A N O N6 R6 D6 Ow OU}
    (run : discovery.Link.owe_parameters mem s = ok s') :
    LinkRecord.Keeps [.ndRouterTold, .owedUp, .owedUpLen] s s' := by
  frame_same [owe_parameters_frame mem run]

end LinkEffect

namespace LinkMarkFree

/-- `discovery.Link.owe_parameters` with the deferral mark cleared on what it returns. -/
def oweParametersN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) :
    Result (Link M A N O N6 R6 D6 Ow OU) :=
  discovery.Link.owe_parameters mem self >>= fun r => ok (withMark .Never r)

/-- `discovery.Link.owe_parameters` is mark-free. -/
theorem oweParameters_mark {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f1 : Usize) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f26 : When) (f27 : When) (d : When) :
    discovery.Link.owe_parameters mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 d f26 f27) =
      (oweParametersN mem (Link.mk f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 .Never f26 f27) >>= fun r => ok (withMark d r)) := by
  unfold oweParametersN
  mark_free [discovery.Link.owe_parameters, parameters_mark, oweUp_mark]

end LinkMarkFree
