import NetProofs.Lemmas.NewNetwork.Conditions
import NetProofs.Lemmas.NewNetwork.Memory
import NetProofs.Lemmas.NewNetwork.Settings

/-! # A new network is as asked

`NetProofs/Acceptance/NewNetwork.lean` has the statement and what it leaves
out. -/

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
answers, with the device as it was, and gives a network or the error of the first thing that does not allow one; when
the heap refuses a request, all it gave goes back; and the network stands on new memory and is a start of the
whole-stack statement, on the settings asked for, at the caller's time. -/
theorem new_network_is_as_asked : NewNetworkIsAsAsked where
  settings := settings_kept
  build R MB driver heap log keeps b h dev caps capable now := by
    have untouched : log h = log h ++ [] := (List.append_nil _).symm
    rcases NetCalls.build_cases keeps capable b now h with ⟨no, run⟩ | ⟨suits, rest⟩
    · exact ⟨_, h, [], run, untouched, ⟨fun serves => no ((serves_iff _ _ _ _).mpr serves), rfl⟩, no_network⟩
    have device := (serves_iff _ _ _ _).mp suits
    rcases rest with ⟨no, run⟩ | ⟨taken, no, run⟩ | ⟨taken, fits, h', ⟨⟨events, did, gaveUp⟩, run⟩ |
      ⟨memory, fresh, ⟨⟨events, did, granted, owns⟩, -⟩, rest⟩⟩
    · exact ⟨_, h, [], run, untouched, ⟨device, no, rfl⟩, no_network⟩
    · exact ⟨_, h, [], run, untouched, ⟨device, taken, fun fits => no ((fits_iff _).mpr fits), rfl⟩, no_network⟩
    · exact ⟨_, h', events, run, did, ⟨device, taken, (fits_iff _).mp fits, gaveUp⟩, no_network⟩
    rcases rest with ⟨no, run⟩ | ⟨numbered, net, run, start, asked⟩
    · exact ⟨_, h', events, run, did, ⟨device, taken, (fits_iff _).mp fits, fun rows => no ((numbered_iff _).mpr rows),
        granted⟩, no_network⟩
    · exact ⟨_, h', events, run, did, ⟨device, taken, (fits_iff _).mp fits, (numbered_iff _).mp numbered, granted⟩,
        this_network ⟨memory, new_memory fresh, owns, start, on_settings asked⟩⟩

end NetAccept
