import DnsEngine.Lemmas.Responder.Rate.Story

/-! # How long an account stays in the table

An account goes only when as many other networks as there are accounts have asked since its last reply (`Story.stays`). For each row holds the
number of its last call, so the row that goes is the one whose network was quiet the longest. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address)
open responder.rate (Account Config Verdict)
open DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

variable {settings : Config} {keep : Address → Address} {accounts : Nat} {asked : List Asked} {rows : List Account}

/-- The row's turn is the number of its network's last call, and `later` are the calls after that one. -/
def LastUsed (keep : Address → Address) (asked : List Asked) (row : Account) (later : List Asked) : Prop :=
  ∃ earlier last, asked = earlier ++ last :: later ∧ row.turn.val = earlier.length + 1 ∧ keep last.client.address = row.prefix ∧
    ∀ one ∈ later, keep one.client.address ≠ row.prefix

theorem Story.used (story : Story settings keep accounts asked rows) (counted : asked.length < 2 ^ 64) :
    ∀ row ∈ rows, row.turn.val ≠ 0 → ∃ later, LastUsed keep asked row later := by
  induction story with
  | new _ free => exact fun row member used => absurd (free row member) used
  | @reply asked rows _ one before counts ih =>
    intro row member used
    have fits : min U64.max (asked.length + 1) = asked.length + 1 := by simp at counted; scalar_tac
    have ih := ih (by simp at counted; omega)
    /- The call is one more after the last of every other network. -/
    have later : ∀ row ∈ rows, row.turn.val ≠ 0 → ¬ Holds (keep one.client.address) row → ∃ later, LastUsed keep (asked ++ [one]) row later := by
      intro row member used other
      obtain ⟨later, earlier, last, whole, turn, isLast, none⟩ := ih row member used
      refine ⟨later ++ [one], earlier, last, by simp [whole], turn, isLast, fun called member => ?_⟩
      rcases List.mem_append.mp member with member | member
      · exact none called member
      · exact List.mem_singleton.mp member ▸ fun same => other ⟨used, same.symm⟩
    have now_ : ∀ {new : Account}, Holds (keep one.client.address) new → new.turn.val = min U64.max (asked.length + 1) →
        ∃ later, LastUsed keep (asked ++ [one]) new later :=
      fun holds turn => ⟨[], asked, one, rfl, turn.trans fits, holds.2.symm, by simp⟩
    obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp member
    cases counts with
    | @own place old new _ there' holds' holds turn =>
      by_cases at_ : j = place
      · obtain rfl : new = row := by grind
        exact now_ holds turn
      · have there : rows[j]? = some row := by grind
        exact later row (List.mem_of_getElem? there) used fun holds => at_ (before.single there there' holds holds')
    | made there none oldest holds turn =>
      rcases List.mem_or_eq_of_mem_set member with member | rfl
      · exact later row member used (none row member)
      · exact now_ holds turn
    | lost none => exact later row member used (none row member)

/-- Two rows with the same turn hold the same network: the calls have different numbers. -/
theorem LastUsed.same {a b : Account} {laterA laterB : List Asked} (lastA : LastUsed keep asked a laterA) (lastB : LastUsed keep asked b laterB)
    (turn : a.turn.val = b.turn.val) : a.prefix = b.prefix := by
  obtain ⟨earlierA, a', rfl, turnA, isA, -⟩ := lastA
  obtain ⟨earlierB, b', whole, turnB, isB, -⟩ := lastB
  obtain ⟨rfl, rfl⟩ := (List.cons.inj (List.append_inj whole (by omega)).2)
  exact isA.symm.trans isB

/-- A network whose turn came later than another's asked since the other's last call. -/
theorem LastUsed.after {a b : Account} {laterA laterB : List Asked} (lastA : LastUsed keep asked a laterA) (lastB : LastUsed keep asked b laterB)
    (turn : a.turn.val < b.turn.val) : ∃ one ∈ laterA, keep one.client.address = b.prefix := by
  obtain ⟨earlierA, a', rfl, turnA, -, -⟩ := lastA
  obtain ⟨earlierB, b', whole, turnB, isB, -⟩ := lastB
  refine ⟨b', List.mem_of_getElem? (i := earlierB.length - earlierA.length - 1) ?_, isB⟩
  have there := congrArg (·[earlierB.length]?) whole
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at there
  rw [List.getElem?_append_right (by omega), show earlierB.length - earlierA.length = earlierB.length - earlierA.length - 1 + 1 by omega,
    List.getElem?_cons_succ] at there
  exact there

/-- There are as many networks among these calls as there are different accounts that they ask for. -/
theorem networksIn_ge (keeps : Keeps settings keep) {prefixes : List Address} (distinct : prefixes.Nodup)
    (all : ∀ at_ ∈ prefixes, ∃ one ∈ asked, keep one.client.address = at_) : prefixes.length ≤ networksIn settings asked := by
  /- The account is a function of the network. -/
  have factors : keep.FactorsThrough (networkOf settings) := fun a b same => (keeps a b).mpr same
  have within : prefixes ⊆ ((asked.map fun one => networkOf settings one.client.address).dedup).map
      (Function.extend (networkOf settings) keep fun _ => Account.EMPTY.prefix) := fun at_ member => by
    obtain ⟨one, there, rfl⟩ := all at_ member
    exact List.mem_map.mpr ⟨_, List.mem_dedup.mpr (List.mem_map_of_mem there), factors.extend_apply _ _⟩
  simpa [networksIn] using (distinct.subperm within).length_le

/-- An account stays in the table when another network asks, or else as many networks as there are accounts have asked since its last reply. -/
theorem Story.stays (keeps : Keeps settings keep) (story : Story settings keep accounts asked rows) (counted : asked.length < 2 ^ 64) {one : Asked}
    {rows' : List Account} (counts : Counts settings (keep one.client.address) one.second (min U64.max (asked.length + 1)) rows one.verdict rows')
    {row : Account} (member : row ∈ rows) {address : Address} (holds : Holds (keep address) row)
    (other : networkOf settings one.client.address ≠ networkOf settings address) :
    row ∈ rows' ∨ ∃ later, LastUsed keep asked row later ∧ accounts ≤ networksIn settings (later ++ [one]) := by
  have story' := Story.reply one story counts
  have different : ¬ Holds (keep one.client.address) row := fun same => other ((keeps _ _).mp (same.2.symm.trans holds.2))
  obtain ⟨j, there⟩ := List.mem_iff_getElem?.mp member
  have length := story'.length
  cases counts with
  | @own place old new _ there' holds' =>
    refine .inl (List.mem_iff_getElem?.mpr ⟨j, ?_⟩)
    grind
  | @made place old new _ there' none oldest now_ =>
    by_cases at_ : j = place
    · obtain rfl : old = row := by grind
      right
      obtain ⟨later, last⟩ := story.used counted old member holds.1
      refine ⟨later, last, ?_⟩
      have set : ∀ {i : Nat} {row : Account}, (rows.set place new)[i]? = some row → row = new ∨ i ≠ place ∧ rows[i]? = some row := by grind
      have used : ∀ {i : Nat} {row : Account}, (rows.set place new)[i]? = some row → row.turn.val ≠ 0 := fun there =>
        (set there).elim (fun same => same ▸ now_.1) fun ⟨_, there⟩ => by
          have := oldest _ (List.mem_of_getElem? there)
          have := holds.1
          omega
      rw [← length, ← List.length_map (f := Account.prefix)]
      refine networksIn_ge keeps (List.nodup_iff_getElem?_ne_getElem?.mpr fun a b before inside same => ?_) fun at_ member => ?_
      · simp only [List.length_map] at inside
        simp only [List.getElem?_map, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem (before.trans inside), Option.map_some,
          Option.some.injEq] at same
        have thereA := List.getElem?_eq_getElem (before.trans inside)
        have thereB := List.getElem?_eq_getElem inside
        exact before.ne (story'.single thereA thereB ⟨used thereA, same⟩ ⟨used thereB, rfl⟩)
      · obtain ⟨account, inTable, rfl⟩ := List.mem_map.mp member
        obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp inTable
        rcases set at_ with rfl | ⟨different, there⟩
        · exact ⟨one, by simp, now_.2.symm⟩
        · obtain ⟨_, last'⟩ := story.used counted account (List.mem_of_getElem? there) (used at_)
          have older := oldest _ (List.mem_of_getElem? there)
          have apart : old.turn.val ≠ account.turn.val := fun same =>
            different (story.single there there' ⟨used at_, (last.same last' same).symm⟩ ⟨holds.1, rfl⟩)
          obtain ⟨called, member, isPrefix⟩ := last.after last' (by omega)
          exact ⟨called, by simp [member], isPrefix⟩
    · exact .inl (List.mem_iff_getElem?.mpr ⟨j, by grind⟩)
  | lost => exact .inl member

end DnsRate
