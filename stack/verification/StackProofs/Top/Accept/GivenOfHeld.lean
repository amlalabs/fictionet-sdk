import StackProofs.Top.Accept.ProgramOf
import StackProofs.Top.Accept.SettingReadsRun

/-! # What the interface answers on what the program gave it

`GivenOf` is about the answers of the interface's reads, `SettingsHeld` about what the stack holds. The
second gives the first.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile}

theorem SettingsHeld.givenOf {state : p.State} {g : Program} (held : SettingsHeld state g) :
    GivenOf state.ifaceState g where
  groups4 n := by
    constructor
    · intro mem
      obtain ⟨group, -, rfl⟩ := (held.groups.same4 n).mp mem
      obtain ⟨joined, run, member⟩ := held.groups.answer4 group
      exact ⟨group, rfl, by rw [run, member.mpr mem]⟩
    · rintro ⟨group, rfl, ran⟩
      exact (held.groups.read4 ran).mp rfl
  groups6 n := by
    constructor
    · intro mem
      obtain ⟨group, -, rfl⟩ := (held.groups.same6 n).mp mem
      obtain ⟨joined, run, member⟩ := held.groups.answer6 group
      exact ⟨group, rfl, by rw [run, member.mpr mem]⟩
    · rintro ⟨group, rfl, ran⟩
      exact (held.groups.read6 ran).mp rfl
  asked :=
    let ⟨list, read, same⟩ := StackEffect.interface_ip_addrs_reads state.ifaceState
    ⟨list, read, same.trans held.given.addresses⟩
  routes :=
    let ⟨list, read, same⟩ := StackEffect.interface_routes_reads state.ifaceState
    ⟨list, read, same.trans held.given.routes⟩

#print axioms SettingsHeld.givenOf

end StackAccept
