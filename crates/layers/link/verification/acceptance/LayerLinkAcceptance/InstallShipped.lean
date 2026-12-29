import LayerLinkAcceptance.Called
import LayerLinkAcceptance.Install
import LinkLayer.Top.Install

/-! # The link that ships installs and withdraws IPv6 addresses by `InstallRule` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkCalls

set_option autoImplicit false

namespace LinkInstall

private theorem without_eq (address : U128) (held : List nd.Own) :
    held.filter (fun row => row.address != address) = without address held :=
  List.filter_congr fun row _ => by by_cases same : row.address = address <;> simp [same]

/-- **`InstallRule` holds of the code that ships.** -/
theorem installRule_shipped (m : Link.Calls.LinkMemory) : InstallRule (shipped m) := by
  intro s t request reached
  obtain ⟨s', ran, left⟩ := reached.called.choose_spec.requested t request
  refine ⟨s', ran, ?_⟩
  cases request with
  | Withdraw address => exact left.rows.trans (without_eq _ _)
  | Install address anycast preferred valid =>
    cases preferred <;> cases valid
    case none.none =>
      have left := left.rows
      rw [without_eq] at left
      exact left
    all_goals exact congrArg rows left

end LinkInstall
