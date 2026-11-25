import TcpLayerTopFrameObs

/-! # Keeping a group of log observers composes (`TcpLayerTopFrameTrans`)

`Obs.Kept.trans`: a step that keeps group `o` from `l1`, `inc` to `l2`,
`inc.appendOwn s1`, followed by one that keeps it from there to `l3` and
`(inc.appendOwn s1).appendOwn s2`, keeps it from `l1`, `inc` to `l3`,
`inc.appendOwn (s1 ++ s2)`. So the events of a step are taken one at a time:
each event class proves which groups one event keeps, and a step of several
events keeps a group when each of its events does.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- Keeping a group composes over consecutive events. -/
theorem Obs.Kept.trans (o : Obs) {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)} {inc : Inc Msg}
    {s1 s2 : List (Ev Msg)}
    (h1 : o.Kept nm l1 inc l2 s1) (h2 : o.Kept nm l2 (Inc.appendOwn inc s1) l3 s2) :
    o.Kept nm l1 inc l3 (s1 ++ s2) := by
  cases o <;>
    simp only [Obs.Kept, keptOf, appendOwn_agreed, appendOwn_start, appendOwn_appendOwn] at h1 h2 ⊢
  case names => exact fun n hn => h2 n (h1 n hn)
  case live =>
    exact ⟨fun x => h2.1 (h1.1 x), fun x => h2.2.1 (h1.2.1 x), fun x => h2.2.2.1 (h1.2.2.1 x),
      fun x => h2.2.2.2.1 (h1.2.2.2.1 x), fun x => h2.2.2.2.2 (h1.2.2.2.2 x)⟩
  case obl => exact fun x => h2 (h1 x)
  case pathRoom => exact fun x => h2 (h1 x)
  case listenLog => exact fun b port x => h2 b port (h1 b port x)
  case congF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case ecnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case karnF =>
    intro Bf Rn bR bM eR eM lwB lwE row x
    exact h2 Bf Rn bR bM eR eM lwB lwE row (h1 Bf Rn bR bM eR eM lwB lwE row x)
  case pfx =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
  case sentAcks =>
    refine ⟨h2.1.trans h1.1, fun n e hn hok => h2.2 n e ?_ (h1.2 n e hn hok)⟩
    obtain ⟨rs, hrs, hnx⟩ := hn
    exact ⟨rs, by rw [h1.1]; exact hrs, hnx⟩
  case ts =>
    refine ⟨fun x => h2.1 (h1.1 x), fun tc2 htc2 => ?_⟩
    obtain ⟨tc1, htc1, a1, a2, a3, a4⟩ := h2.2 tc2 htc2
    obtain ⟨tc, htc, b1, b2, b3, b4⟩ := h1.2 tc1 htc1
    exact ⟨tc, htc, a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4⟩
  case stall =>
    refine ⟨h2.1.trans h1.1, fun y hy => ?_⟩
    obtain ⟨a1, a2, a3⟩ := h1.2 y hy
    obtain ⟨b1, b2, b3⟩ := h2.2 y (by rw [h1.1]; exact hy)
    exact ⟨b1.trans a1, b2.trans a2, fun k hk => b3 k (a3 k hk)⟩
  all_goals first
    | exact h2.trans h1
    | simp only [h2, h1, and_self, implies_true]

/-- Keeping a list of groups composes over consecutive events. -/
theorem Obs.kept_trans_all {kept : List Obs} {nm : Nat} {l1 l2 l3 : List (CallsEv Msg)}
    {inc : Inc Msg} {s1 s2 : List (Ev Msg)}
    (h1 : ∀ o ∈ kept, o.Kept nm l1 inc l2 s1)
    (h2 : ∀ o ∈ kept, o.Kept nm l2 (Inc.appendOwn inc s1) l3 s2) :
    ∀ o ∈ kept, o.Kept nm l1 inc l3 (s1 ++ s2) :=
  fun o ho => Obs.Kept.trans o (h1 o ho) (h2 o ho)

end TcpLayerTopFrame
