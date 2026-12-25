import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Top.Form.Rule

/-! # What a call that sets something logs at a time

Ticks to that time, the ARP entries out of date or displaced, and one event for each setting. -/

open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {c₀ : _root_.Link.Calls.Config} {t : Nat}

def SettingAt (t : Nat) : LinkConfigEv → Prop
  | .normal e => e = .tick t ∨ (∃ entry after, e = .station (.flush t entry after)) ∨
      ∃ entry at_, e = .station (.forget entry at_)
  | .directRequest6 t' _ _ _ => t' = t
  | _ => True

theorem settings_at {es : List LinkConfigEv} (settings : ∀ e ∈ es, SettingAt t e) : (linkConfigRfc c₀).At t es := by
  intro e here t' timed
  have setting := settings e here
  cases e with
  | normal e => rcases setting with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases timed <;> rfl
  | directRequest6 _ _ _ _ => cases timed; exact setting
  | _ => cases timed

theorem onlyTime_settings {ticks : List _root_.Link.Calls.Ev} (only_ : OnlyTime t ticks) :
    ∀ e ∈ ticks.map LinkConfigEv.normal, SettingAt t e := by
  intro e here
  obtain ⟨tick, there, rfl⟩ := List.mem_map.mp here
  exact (only_ tick there).imp_right Or.inl

end LinkLayerForm
