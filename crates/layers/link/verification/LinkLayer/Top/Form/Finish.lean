import LinkLayer.Top.Form.Normal

/-! # A state of the form that Link's own events finish

`Finishes c₀ cs t`: events of Link's own rules, at `t` or later, take `cs` to a state that owes nothing.
No setting changes on the way. A log at such a state can be finished from `t` (`Finishes.recoverable`). -/

open Machines.Rfc

set_option autoImplicit false

namespace LinkLayerForm

def Finishes (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) (t : Nat) : Prop :=
  ∃ (es : List _root_.Link.Calls.Ev) (q : _root_.Link.Calls.State),
    (∀ e ∈ es, (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).Own e) ∧
    (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).From t es ∧
    Runs (fun x => x = cs.state) (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q ∧
    _root_.Link.Calls.Done (effectiveConfig c₀ cs) q

theorem Finishes.recoverable {c₀ : _root_.Link.Calls.Config} {cs : LinkConfigState} {t : Nat}
    (finishes : Finishes c₀ cs t) {l : List LinkConfigEv}
    (runs : Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    (linkConfigRfc c₀).Recoverable l t := by
  obtain ⟨es, q, own, later, ran, done⟩ := finishes
  refine ⟨es.map .normal, ?_, ?_, { cs with state := q }, linkConfigRuns_append_normal runs ran, done⟩
  · intro e member
    obtain ⟨e, there, rfl⟩ := List.mem_map.mp member
    exact own e there
  · intro e member t' timed
    obtain ⟨e, there, rfl⟩ := List.mem_map.mp member
    exact later e there t' timed

end LinkLayerForm
