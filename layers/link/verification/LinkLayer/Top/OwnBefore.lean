import LinkLayer.Lemmas.Progress.OwnSource
import LinkLayer.Top.AssignedKept

/-! # An address that Link has at the end of a poll it had all through it

No event but a request gives Link an IPv6 address, and none turns IPv6 on again. So while no event of the log is a request, an
address that Link has at the end it had before, and IPv6 was on when it is on at the end (`own_before`). -/

open LinkLayerProgress
open _root_.Link.Nd (Ip6)

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {more : List LinkConfigEv} {cs cs' : LinkConfigState}

private theorem step_own {e : LinkConfigEv} (step : LinkConfigStep c₀ cs e cs') (quiet : e.request6 = none) :
    (∀ a ∈ cs'.state.nd.own.map (·.address), a ∈ cs.state.nd.own.map (·.address)) ∧
      (cs'.state.nd.ipv6Disabled = false → cs.state.nd.ipv6Disabled = false) := by
  cases e with
  | normal ev =>
    have from_ := (owned_of_step step.1 (by rintro _ _ _ _ rfl; cases quiet)).own
    exact ⟨fun _ => from_.address, from_.on⟩
  | directAddress4 _ =>
    have from_ := (owned_of_step step.1 nofun).own
    exact ⟨fun _ => from_.address, from_.on⟩
  | directRequest6 _ _ _ _ => cases quiet
  | directSetIpv4Broadcasts _ | directSetAddress _ => rw [step]; exact ⟨fun _ => id, id⟩
  | directLearn4 _ _ _ => rw [step.2]; exact ⟨fun _ => id, id⟩

theorem own_before (runs : Machines.Rfc.Runs (· = cs) (LinkConfigStep c₀) more cs') (quiet : ∀ e ∈ more, e.request6 = none) :
    (∀ a ∈ cs'.state.nd.own.map (·.address), a ∈ cs.state.nd.own.map (·.address)) ∧
      (cs'.state.nd.ipv6Disabled = false → cs.state.nd.ipv6Disabled = false) := by
  induction runs with
  | nil same => subst same; exact ⟨fun _ => id, id⟩
  | snoc _ step ih =>
    have ⟨had, on⟩ := ih fun e here => quiet e (List.mem_append_left _ here)
    have ⟨had', on'⟩ := step_own step (quiet _ (by simp))
    exact ⟨fun a here => had a (had' a here), on ∘ on'⟩

end LinkLayerForm
