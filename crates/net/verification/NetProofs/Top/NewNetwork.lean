import NetProofs.Lemmas.NewNetwork.Conditions
import NetProofs.Lemmas.NewNetwork.Memory
import NetProofs.Lemmas.NewNetwork.Settings

/-! # A new network is as asked

`NetProofs/Acceptance/NewNetwork.lean` has the statement and what it leaves
out: `Builder::build_in`, and a run where the allocator grants the first of two
equal requests and refuses the second. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll

set_option autoImplicit false

namespace NetAccept

private theorem no_network {α ε : Type} {why : ε} {P : α → Prop} :
    ∀ made, (core.result.Result.Err why : core.result.Result α ε) = .Ok made → P made := by
  intro _ none_
  cases none_

private theorem this_network {α ε : Type} {net : α} {P : α → Prop} (is : P net) :
    ∀ made, (core.result.Result.Ok net : core.result.Result α ε) = .Ok made → P made := by
  rintro _ ⟨⟩
  exact is

/-- **A new network is as asked**: each call on the settings changes its own and no other; `Builder::build` always
answers, with the device as it was, and gives a network or the error of the first thing that does not allow one; and
the network stands on new memory and is a start of the whole-stack statement, on the settings asked for, at the
caller's time. -/
theorem new_network_is_as_asked : NewNetworkIsAsAsked where
  settings := settings_kept
  build R MB driver b dev caps capable now := by
    rcases NetCalls.build_cases (R := R) (MB := MB) capable b now with ⟨no, run⟩ | ⟨ports, no, run⟩ |
      ⟨ports, suits, rest⟩
    · exact ⟨_, run, fun given => no ((ports_iff _ _).mpr given), no_network⟩
    · exact ⟨_, run, ⟨(ports_iff _ _).mp ports, fun serves => no ((serves_iff _ _ _ _).mpr serves)⟩, no_network⟩
    have device := And.intro ((ports_iff _ _).mp ports) ((serves_iff _ _ _ _).mp suits)
    rcases rest with ⟨no, run⟩ | ⟨taken, no, run⟩ | ⟨taken, fits, no, run⟩ |
      ⟨taken, fits, given, numbered, net, run, memory, fresh, start, asked⟩
    · exact ⟨_, run, ⟨device, no⟩, no_network⟩
    · exact ⟨_, run, ⟨device, taken, fun fits => no ((fits_iff _).mpr fits)⟩, no_network⟩
    · exact ⟨_, run, ⟨device, taken, (fits_iff _).mp fits, fun ⟨room, rows⟩ =>
        no ⟨(room_iff _).mpr room, (numbered_iff _).mpr rows⟩⟩, no_network⟩
    · refine ⟨_, run, ⟨device, taken, (fits_iff _).mp fits, (room_iff _).mp given, (numbered_iff _).mp numbered⟩,
        this_network ?_⟩
      exact ⟨memory, new_memory fresh, start, on_settings asked⟩

end NetAccept
