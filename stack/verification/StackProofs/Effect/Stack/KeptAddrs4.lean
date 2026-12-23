import FictionetStack.Groups.kept_addrs4_loop
import LinkLayer.Top.Address4
import CoreProofs.Lemmas.Loop.Admissible

/-! # `kept_addrs4`, the one place proofs read it

How many of Link's IPv4 addresses, from the first on, are the ones a
configuration gives in the same order. They are all of them when Link holds
what those addresses leave on it. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip
open LinkAddress4 (held4)

set_option autoImplicit false

namespace StackEffect

/-- The link as the stack holds it. -/
private abbrev StackLink :=
  fictionet_layer_link.Link fictionet_layer_link.memory.Arrays (Array U32 4#usize)
    (Array fictionet_layer_link.Neighbour 8#usize) (Array fictionet_layer_link.nd.Own 4#usize)
    (Array fictionet_layer_link.nd.Neighbour6 8#usize) (Array fictionet_layer_link.nd.Router6 2#usize)
    (Array fictionet_layer_link.nd.Dest6 8#usize) (Array fictionet_layer_link.Owed 8#usize)
    (Array fictionet_layer_link.OwedUp 32#usize)

/-- What a Link that holds `held` holds after it is asked for `address`: four at the most, each once. -/
def heldWith (held : List U32) (address : U32) : List U32 :=
  if address ∈ held ∨ held.length = 4 then held else held ++ [address]

/-- The addresses a Link with none holds after `asked` are asked for in order. -/
def given4 (asked : List U32) : List U32 :=
  asked.foldl heldWith []

theorem given4_append (asked : List U32) (address : U32) :
    given4 (asked ++ [address]) = heldWith (given4 asked) address := by
  simp [given4, List.foldl_append]

/-- Asking for more leaves the addresses held before in front. -/
theorem given4_prefix (asked more : List U32) : given4 asked <+: given4 (asked ++ more) := by
  induction more generalizing asked with
  | nil => simp
  | cons address more ih =>
    refine List.IsPrefix.trans ?_ (by simpa using ih (asked ++ [address]))
    rw [given4_append]
    by_cases stays : address ∈ given4 asked ∨ (given4 asked).length = 4
    · rw [heldWith, ite_eq_left stays]
    · rw [heldWith, ite_eq_right stays]; exact List.prefix_append _ _

/-- The IPv4 addresses of the first `n` given. -/
def asks4 (addrs4 : Array Cidr4 8#usize) (n : Nat) : List U32 :=
  (addrs4.val.take n).map Cidr4.address

theorem asks4_succ {addrs4 : Array Cidr4 8#usize} {n : Nat} {cidr : Cidr4} (read : addrs4.val[n]? = some cidr) :
    asks4 addrs4 (n + 1) = asks4 addrs4 n ++ [cidr.address] := by
  simp [asks4, List.take_add_one, read]

theorem asks4_upto (addrs4 : Array Cidr4 8#usize) {n m : Nat} (le : n ≤ m) :
    ∃ more, asks4 addrs4 m = asks4 addrs4 n ++ more :=
  ⟨((addrs4.val.drop n).take (m - n)).map Cidr4.address, by
    rw [asks4, asks4, ← List.map_append, ← List.take_add, Nat.add_sub_of_le le]⟩

/-- `kept_addrs4` answers `kept`. -/
structure KeptAddrs4 (link : StackLink) (addrs4 : Array Cidr4 8#usize) (len kept : Usize) : Prop where
  run : kept_addrs4 link addrs4 len = ok kept
  le : kept.val ≤ link.addresses_len.val
  /-- The addresses in front are the ones some of those given leave. -/
  front : ∃ n ≤ len.val, (held4 link).take kept.val = given4 (asks4 addrs4 n)
  /-- They are all of them when Link holds what is given. -/
  all : held4 link = given4 (asks4 addrs4 len.val) → kept = link.addresses_len

private theorem held4_length {link : StackLink} (rows : link.addresses_len.val ≤ 4) :
    (held4 link).length = link.addresses_len.val := by
  rw [held4, List.length_take, show link.addresses.val.length = 4 from link.addresses.property]
  omega

private theorem held4_at {link : StackLink} {j : Nat} (below : j < link.addresses_len.val) :
    (held4 link)[j]? = link.addresses.val[j]? := by
  rw [held4, List.getElem?_take_of_lt below]

private theorem kept_addrs4_loop_spec {link : StackLink} (rows : link.addresses_len.val ≤ 4)
    (addrs4 : Array Cidr4 8#usize) {len : Usize} (fits : len.val ≤ 8) :
    ∀ (left : Nat) (kept at_ : Usize), len.val - at_.val ≤ left → at_.val ≤ len.val →
      kept.val ≤ link.addresses_len.val → (held4 link).take kept.val = given4 (asks4 addrs4 at_.val) →
      ∃ out, kept_addrs4_loop link addrs4 len kept at_ = ok out ∧ out.val ≤ link.addresses_len.val ∧
        (∃ n ≤ len.val, (held4 link).take out.val = given4 (asks4 addrs4 n)) ∧
        (held4 link = given4 (asks4 addrs4 len.val) → out = link.addresses_len) := by
  intro left
  induction left with
  | zero =>
    intro kept at_ bound inside le front
    have last : at_.val = len.val := by omega
    rw [kept_addrs4_loop.eq_1, ite_eq_right (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro more
      have : at_.val < len.val := more.1
      omega)]
    refine ⟨kept, rfl, le, ⟨_, inside, front⟩, fun all => UScalar.eq_of_val_eq ?_⟩
    rw [last, ← all] at front
    have size := congrArg List.length front
    rw [List.length_take, held4_length rows] at size
    omega
  | succ left ih =>
    intro kept at_ bound inside le front
    rw [kept_addrs4_loop.eq_1]
    by_cases more : at_.val < len.val ∧ kept.val < link.addresses_len.val
    · obtain ⟨given, below⟩ := more
      rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨given, below⟩)]
      have eight : at_.val < addrs4.val.length := by rw [addrs4.property]; exact Nat.lt_of_lt_of_le given fits
      obtain ⟨cidr, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec addrs4 at_ eight)
      have here : addrs4.val[at_.val]? = some cidr := by rw [List.getElem?_eq_getElem eight, value]
      obtain ⟨place, found⟩ := LinkAddress4.place4_answers link cidr.address rows
      have size : ((held4 link).take kept.val).length = kept.val := by
        rw [List.length_take, held4_length rows]; omega
      have next := given4_append (asks4 addrs4 at_.val) cidr.address
      rw [← asks4_succ here, ← front] at next
      have absent : kept.val ≤ place.val → cidr.address ∉ (held4 link).take kept.val := by
        intro past member
        obtain ⟨j, inTake, at_j⟩ := List.getElem_of_mem member
        rw [size] at inTake
        refine found.before j (by omega) ?_
        rw [← held4_at (by omega), ← List.getElem?_take_of_lt inTake,
          List.getElem?_eq_getElem (by rw [size]; exact inTake), at_j]
      have added : kept.val ≤ place.val →
          given4 (asks4 addrs4 (at_.val + 1)) = (held4 link).take kept.val ++ [cidr.address] := by
        intro past
        rw [next, heldWith, ite_eq_right (by rintro (member | full); exacts [absent past member, by omega])]
      have run := found.run
      simp only [read, Std.bind_ok]
      erw [run]
      simp only [Std.bind_ok]
      obtain ⟨at1, step, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have one : at1.val = at_.val + 1 := sum
      by_cases past : kept.val < place.val
      · rw [ite_eq_left (show place > kept from past)]
        refine ⟨kept, rfl, le, ⟨_, inside, front⟩, fun all => ?_⟩
        obtain ⟨rest, split⟩ := asks4_upto addrs4 (show at_.val + 1 ≤ len.val from given)
        have ahead := given4_prefix (asks4 addrs4 (at_.val + 1)) rest
        rw [← split, ← all, added (Nat.le_of_lt past)] at ahead
        obtain ⟨behind, whole⟩ := ahead
        have reads := held4_at below
        rw [← whole, List.append_assoc, List.getElem?_append_right (by omega), size, Nat.sub_self] at reads
        exact absurd reads.symm (found.before kept.val past)
      · rw [ite_eq_right (show ¬ place > kept from past)]
        by_cases same : place = kept
        · subst same
          obtain ⟨kept1, grows, more1⟩ := Library.ok_of_spec
            (Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
          have kept1Is : kept1.val = place.val + 1 := more1
          simp only [↓reduceIte, grows, step, Std.bind_ok]
          refine ih kept1 at1 (by omega) (by omega) (by omega) ?_
          rw [one, added (Nat.le_refl _), kept1Is, List.take_add_one, held4_at below, found.found below]
          rfl
        · have earlier : place.val < kept.val := by
            have : place.val ≠ kept.val := fun equal => same (UScalar.eq_of_val_eq equal)
            omega
          simp only [same, ↓reduceIte, step, Std.bind_ok]
          refine ih kept at1 (by omega) (by omega) le ?_
          have member : cidr.address ∈ (held4 link).take kept.val := by
            refine List.mem_of_getElem? (i := place.val) ?_
            rw [List.getElem?_take_of_lt earlier, held4_at (by omega)]
            exact found.found (by omega)
          rw [one, next, heldWith, ite_eq_left (Or.inl member)]
    · rw [ite_eq_right (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact fun goes => more ⟨goes.1, goes.2⟩)]
      refine ⟨kept, rfl, le, ⟨_, inside, front⟩, fun all => UScalar.eq_of_val_eq ?_⟩
      by_cases last : at_.val < len.val
      · omega
      · rw [show at_.val = len.val by omega, ← all] at front
        have size := congrArg List.length front
        rw [List.length_take, held4_length rows] at size
        omega

theorem kept_addrs4_spec {link : StackLink} (rows : link.addresses_len.val ≤ 4) (addrs4 : Array Cidr4 8#usize)
    {len : Usize} (fits : len.val ≤ 8) : ∃ kept, KeptAddrs4 link addrs4 len kept := by
  obtain ⟨kept, run, le, front, all⟩ := kept_addrs4_loop_spec rows addrs4 fits _ 0#usize 0#usize (Nat.le_refl _)
    (Nat.zero_le _) (Nat.zero_le _) (by simp [asks4, given4])
  exact ⟨kept, run, le, front, all⟩

/-- A Link with no address keeps none. -/
theorem kept_addrs4_none {link : StackLink} (none : link.addresses_len = 0#usize) (addrs4 : Array Cidr4 8#usize)
    (len : Usize) : kept_addrs4 link addrs4 len = ok 0#usize := by
  rw [kept_addrs4, kept_addrs4_loop.eq_1]
  simp [none]

/-- It reads Link's addresses and their count alone. -/
theorem kept_addrs4_same {link other : StackLink} (table : other.addresses = link.addresses)
    (count : other.addresses_len = link.addresses_len) {addrs4 : Array Cidr4 8#usize} {len kept : Usize}
    (run : kept_addrs4 link addrs4 len = ok kept) : kept_addrs4 other addrs4 len = ok kept := by
  have loop : ∀ kept at_ out, kept_addrs4_loop link addrs4 len kept at_ = ok out →
      kept_addrs4_loop other addrs4 len kept at_ = ok out := by
    refine kept_addrs4_loop.fixpoint_induct link addrs4 len
      (motive := fun f => ∀ kept at_ out, f kept at_ = ok out → kept_addrs4_loop other addrs4 len kept at_ = ok out)
      (Loop.answers_admissible2 fun kept at_ out => kept_addrs4_loop other addrs4 len kept at_ = ok out) ?_
    intro rec ih kept at_ out run
    dsimp only at run
    rw [kept_addrs4_loop.eq_1, count]
    split at run
    · next more =>
      rw [ite_eq_left more]
      obtain ⟨cidr, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨place, found, run⟩ := Library.bind_ok_inv run
      rw [read, Std.bind_ok]
      erw [LinkAddress4.place4_reads table count cidr.address, found]
      rw [Std.bind_ok]
      split at run
      · next past => rw [ite_eq_left past]; exact run
      · next past =>
        rw [ite_eq_right past]
        obtain ⟨kept1, grows, run⟩ := Library.bind_ok_inv run
        obtain ⟨at1, step, run⟩ := Library.bind_ok_inv run
        rw [grows, Std.bind_ok, step, Std.bind_ok]
        exact ih kept1 at1 out run
    · next stop => rw [ite_eq_right stop]; exact run
  exact loop _ _ _ run

#print axioms kept_addrs4_spec
#print axioms kept_addrs4_none
#print axioms kept_addrs4_same

end StackEffect
