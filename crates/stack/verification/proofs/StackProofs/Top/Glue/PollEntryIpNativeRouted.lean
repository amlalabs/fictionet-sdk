import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Settings.CallsAt
import StackProofs.Top.Driven.Seams
import StackProofs.Top.Glue.PollEntryIpNativeMinMtuInv

/-! # The stack's IP invariant when the clock moves, and between two calls -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : StackDriven.IpState im} {q : Whole.State}

theorem IpNativeEvolvedInv.with_now (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {now' : U64}
    (later : s.host.now.val ≤ now'.val) (below : now'.val < U64.max) :
    IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with now := now' } } q :=
  .of_routed (inv.routed.withNow later below) inv.held_assigned

/-- `Host.set_now` at any time keeps the relation: the clock becomes the later of itself and the time of the call. -/
theorem IpNativeEvolvedInv.with_set_now_later (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64) :
    ∃ h', Host.set_now (ipMem im) s.host now = ok h' ∧ h'.now.val = max s.host.now.val (callNow now).val ∧
      redirOf h' = redirOf s.host ∧ IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q := by
  have run := set_now_route_cache_eq (ipMem im) s.host now
  have kept := inv.routed.set_now run
  exact ⟨_, run, set_now_now_val _ _ _ _ run, kept.2, .of_routed kept.1 inv.held_assigned⟩

/-- The path MTUs learned age to the time `t`, in one silent event. -/
theorem IpNativeEvolvedInv.age_step (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (t : Nat)
    (after : q.aged ≤ t) (by_now : t ≤ s.host.now.val) :
    ∃ keep4 keep6 qa, Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.age t keep4 keep6) qa ∧
      IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s qa ∧
      qa = { q with pmtu4 := qa.pmtu4, paths := { q.paths with paths := qa.paths.paths }, aged := t } := by
  obtain ⟨keep4, keep6, qa, step, aged, same⟩ := inv.routed.age after by_now
  exact ⟨keep4, keep6, qa, step _ _, .of_routed aged (by rw [same]; exact inv.held_assigned), same⟩

/-- The relation between two calls. -/
theorem _root_.IpLayerTop.CallsAt.native {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {st : IpEvolvedState}
    (here : CallsAt (ipMem im) c₀ limits h k s st) :
    IpNativeEvolvedInv h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s st.q := by
  obtain ⟨places, read, room⟩ := here.room6
  obtain rfl : s.host.v6.to_slice = places := Library.ok_inj read
  refine .of_routed here.at_.inv ?_
  rw [here.held, here.addresses, Nat.min_eq_right (by simpa using room)]

end StackGlue.Poll
