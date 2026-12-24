import StackProofs.Acceptance.Reads
import StackProofs.Top.Accept.ProgramOf

/-! # The whole-stack statement, `CallShows.reads`: the groups, the addresses and the routes

Three arms of `ReadsTrue`: `group` (for `has_group4` and for `has_group6`), `addresses` and `routes`.
Each answer is what the ledger has, by `ProgramOf.given` at the state of the call.

Arms of the clause, not the clause. `ProgramOf.given` is proved kept only over the calls that leave
the interface's state as it was. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

theorem readsTrue_group4 (program : ProgramOf o s before g r) {group : U32} {joined : Bool}
    (ran : Stack.has_group4 before.ifaceState.stack group = ok joined) (r' : Records) (step : Step) :
    ReadsTrue o s r' g step (.group false group.val joined) := by
  show joined = true ↔ (false, group.val) ∈ g.groups
  rw [program.given.groups4]
  constructor
  · rintro rfl
    exact ⟨group, rfl, ran⟩
  · rintro ⟨other, same, ran'⟩
    obtain rfl : other = group := UScalar.eq_of_val_eq same
    exact Library.ok_inj (ran.symm.trans ran')

theorem readsTrue_group6 (program : ProgramOf o s before g r) {group : U128} {joined : Bool}
    (ran : Stack.has_group6 before.ifaceState.stack group = ok joined) (r' : Records) (step : Step) :
    ReadsTrue o s r' g step (.group true group.val joined) := by
  show joined = true ↔ (true, group.val) ∈ g.groups
  rw [program.given.groups6]
  constructor
  · rintro rfl
    exact ⟨group, rfl, ran⟩
  · rintro ⟨other, same, ran'⟩
    obtain rfl : other = group := UScalar.eq_of_val_eq same
    exact Library.ok_inj (ran.symm.trans ran')

theorem readsTrue_addresses (program : ProgramOf o s before g r)
    {answer : Slice fictionet_layer_ip.given.GivenCidr}
    (ran : iface.InterfaceOf.ip_addrs before.ifaceState = ok answer) (r' : Records) (step : Step) :
    ReadsTrue o s r' g step (.addresses answer.val) := by
  obtain ⟨list, read, same⟩ := program.given.asked
  cases Library.ok_inj (read.symm.trans ran)
  exact same

theorem readsTrue_routes (program : ProgramOf o s before g r)
    {answer : Slice fictionet_layer_ip.given.GivenRoute}
    (ran : iface.InterfaceOf.routes before.ifaceState = ok answer) (r' : Records) (step : Step) :
    ReadsTrue o s r' g step (.routes answer.val) := by
  obtain ⟨list, read, same⟩ := program.given.routes
  cases Library.ok_inj (read.symm.trans ran)
  exact same

#print axioms readsTrue_group4
#print axioms readsTrue_group6
#print axioms readsTrue_addresses
#print axioms readsTrue_routes

end StackAccept
