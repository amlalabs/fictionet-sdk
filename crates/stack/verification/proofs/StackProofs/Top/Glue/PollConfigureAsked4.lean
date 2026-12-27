import FictionetStack.Groups.contains_addr4_loop
import StackProofs.Effect.AddressCount
import StackProofs.Top.Glue.PollConfigureLinkHeld

/-! # The IPv4 addresses a configuration asks for

`contains_addr4` answers whether an address is one of them. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip

set_option autoImplicit false

namespace StackGlue.Poll

/-- The IPv4 addresses asked for from place `i`, in their order. -/
def asked4 (addrs4 : Array Cidr4 8#usize) (len4 i : Usize) : List U32 :=
  ((addrs4.val.take len4.val).drop i.val).map Cidr4.address

/-- The IPv4 addresses `configure` installs from place `i`, in their order: the ones asked for there, each at its
first place only. -/
def installs4 (addrs4 : Array Cidr4 8#usize) (len4 i : Usize) : List U32 :=
  ((asked4 addrs4 len4 i).filter fun address => address ∉ asked4 addrs4 i 0#usize).eraseDups

private theorem contains_addr4_loop_answers (addrs4 : Array Cidr4 8#usize) (address : U32) {limit : Usize}
    (bound : limit.val ≤ 8) :
    ∀ (left : Nat) (at_ : Usize) (seen : Bool), limit.val - at_.val = left →
      ∃ found, contains_addr4_loop addrs4 address limit seen at_ = ok found ∧
        (found = true ↔ seen = true ∨ address ∈ asked4 addrs4 limit at_) := by
  have size : addrs4.val.length = 8 := addrs4.property
  intro left
  induction left with
  | zero =>
    intro at_ seen none
    have stop : ¬ at_ < limit := by intro less; have : at_.val < limit.val := less; omega
    refine ⟨seen, by rw [contains_addr4_loop, ite_eq_right stop], ?_⟩
    rw [asked4, List.drop_of_length_le (by rw [List.length_take]; omega)]
    simp
  | succ left ih =>
    intro at_ seen some
    have goes : at_.val < limit.val := by omega
    have go : at_ < limit := goes
    obtain ⟨cidr, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec addrs4 at_ (by scalar_tac))
    obtain ⟨next, step, place⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have place : next.val = at_.val + 1 := by simpa using place
    have first : asked4 addrs4 limit at_ = cidr.address :: asked4 addrs4 limit next := by
      have inside : at_.val < (addrs4.val.take limit.val).length := by rw [List.length_take]; omega
      rw [asked4, asked4, List.drop_eq_getElem_cons inside, List.map_cons, place, List.getElem_take, value]
    rw [contains_addr4_loop, ite_eq_left go, read, Std.bind_ok]
    by_cases same : cidr.address = address
    · obtain ⟨found, run, answer⟩ := ih next true (by omega)
      refine ⟨found, by rw [ite_eq_left same, Std.bind_ok, step, Std.bind_ok, run], ?_⟩
      rw [answer, first]
      simp [same]
    · obtain ⟨found, run, answer⟩ := ih next seen (by omega)
      refine ⟨found, by rw [ite_eq_right same, Std.bind_ok, step, Std.bind_ok, run], ?_⟩
      rw [answer, first]
      simp [Ne.symm same]

/-- `contains_addr4` answers, and reads exactly the addresses asked for. -/
theorem contains_addr4_answers (addrs4 : Array Cidr4 8#usize) (len4 : Usize) (address : U32) :
    ∃ found, contains_addr4 addrs4 len4 address = ok found ∧
      (found = true ↔ address ∈ asked4 addrs4 len4 0#usize) := by
  have size : addrs4.val.length = 8 := addrs4.property
  unfold contains_addr4
  rw [StackEffect.iface_max_addr_count_eq, Std.bind_ok]
  by_cases less : len4 < 8#usize
  · have small : len4.val < 8 := less
    obtain ⟨found, run, answer⟩ := contains_addr4_loop_answers addrs4 address (limit := len4) (by omega) _ 0#usize false rfl
    exact ⟨found, by rw [ite_eq_left less, Std.bind_ok, run], by simpa using answer⟩
  · have most : ¬ len4.val < 8 := less
    obtain ⟨found, run, answer⟩ :=
      contains_addr4_loop_answers addrs4 address (limit := 8#usize) (by decide) _ 0#usize false rfl
    have all : asked4 addrs4 len4 0#usize = asked4 addrs4 8#usize 0#usize := by
      rw [asked4, asked4, List.take_of_length_le (by omega), List.take_of_length_le (by rw [size]; decide)]
    exact ⟨found, by rw [ite_eq_right less, Std.bind_ok, run], by rw [all]; simpa using answer⟩

/-- What the list gives from place `i` on is what it has there, then what it gives from the next place on. -/
theorem cidrs4_next {addrs4 : Array Cidr4 8#usize} {len4 i next : Usize} {cidr : Cidr4} (more : i < len4)
    (read : Array.index_usize addrs4 i = ok cidr) (after : next.val = i.val + 1) :
    (addrs4.val.take len4.val).drop i.val = cidr :: (addrs4.val.take len4.val).drop next.val := by
  have at_ : (addrs4.val.take len4.val)[i.val]? = some cidr := by
    rw [List.getElem?_take_of_lt more]; exact index_usize_read read
  obtain ⟨below, same⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.drop_eq_getElem_cons below, same, after]

/-- The address at place `i` is the next one asked for. -/
theorem asked4_next {addrs4 : Array Cidr4 8#usize} {len4 i next : Usize} {cidr : Cidr4} (more : i < len4)
    (read : Array.index_usize addrs4 i = ok cidr) (after : next.val = i.val + 1) :
    asked4 addrs4 len4 i = cidr.address :: asked4 addrs4 len4 next := by
  rw [asked4, cidrs4_next more read after, List.map_cons, asked4]

/-- The addresses asked for before the place after `i`: those before `i`, and the one there. -/
private theorem asked4_before {addrs4 : Array Cidr4 8#usize} {i next : Usize} {cidr : Cidr4}
    (read : Array.index_usize addrs4 i = ok cidr) (after : next.val = i.val + 1) :
    asked4 addrs4 next 0#usize = asked4 addrs4 i 0#usize ++ [cidr.address] := by
  have here := index_usize_read read
  simp [asked4, after, List.take_add_one, here]

/-- An address asked for before is not installed again. -/
theorem installs4_named {addrs4 : Array Cidr4 8#usize} {len4 i next : Usize} {cidr : Cidr4} (more : i < len4)
    (read : Array.index_usize addrs4 i = ok cidr) (after : next.val = i.val + 1)
    (named : cidr.address ∈ asked4 addrs4 i 0#usize) : installs4 addrs4 len4 i = installs4 addrs4 len4 next := by
  unfold installs4
  rw [asked4_next more read after, List.filter_cons_of_neg (by simpa using named), asked4_before read after]
  congr 1
  apply List.filter_congr
  intro address _
  have : address = cidr.address → address ∈ asked4 addrs4 i 0#usize := fun same => same ▸ named
  simp only [List.mem_append, List.mem_singleton]
  grind

/-- An address not asked for before is the next one installed. -/
theorem installs4_new {addrs4 : Array Cidr4 8#usize} {len4 i next : Usize} {cidr : Cidr4} (more : i < len4)
    (read : Array.index_usize addrs4 i = ok cidr) (after : next.val = i.val + 1)
    (new : cidr.address ∉ asked4 addrs4 i 0#usize) :
    installs4 addrs4 len4 i = cidr.address :: installs4 addrs4 len4 next := by
  unfold installs4
  rw [asked4_next more read after, List.filter_cons_of_pos (by simpa using new), List.eraseDups_cons,
    asked4_before read after, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro address _
  simp only [List.mem_append, List.mem_singleton]
  grind

/-- Past the last place nothing is left to install. -/
theorem installs4_past {addrs4 : Array Cidr4 8#usize} {len4 i : Usize} (past : ¬ i < len4) :
    installs4 addrs4 len4 i = [] := by
  have past : len4.val ≤ i.val := Nat.le_of_not_lt past
  have none_ : asked4 addrs4 len4 i = [] := by
    unfold asked4
    rw [List.drop_eq_nil_of_le ((List.length_take_le _ _).trans past)]; rfl
  simp [installs4, none_]

#print axioms contains_addr4_answers
#print axioms installs4_named
#print axioms installs4_new

end StackGlue.Poll
