import DnsEngine.Lemmas.Responder.Rate.Debt
import DnsEngine.Lemmas.Responder.Rate.Stays

/-! # A network that keeps its account gets no more than the rate

The clause `bounded` of `LimitsReplies`, for the rate limit that runs. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address)
open responder.rate (Account Config Verdict)
open DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

variable {settings : Config} {keep : Address → Address} {accounts first : Nat} {asked part calls : List Asked} {rows : List Account}
  {one : Asked} {old new : Account}

/-- The whole replies among these calls and the credits that the account has left are no more than the rate allows from the second `first` to the
last call. -/
def Spent (settings : Config) (first : Nat) (calls : List Asked) (account : Account) : Prop :=
  ∃ last ∈ calls.getLast?, last.second ≤ account.second.val ∧ account.second.val ≤ last.second + 5 ∧
    ((calls.map Asked.verdict).count .Send + max account.balance.val 0 : Int) ≤ settings.responses_per_second.val * (last.second - first + 1)

private theorem spent_start (limited : settings.responses_per_second.val ≠ 0) (inTime : first ≤ one.second) (sound : Sound settings new)
    (second : one.second ≤ new.second.val ∧ new.second.val ≤ one.second + 5) : Spent settings first [one] new := by
  refine ⟨one, rfl, second.1, second.2, ?_⟩
  have below := sound.below
  have few : [one.verdict].count .Send ≤ 1 := List.count_le_length
  have := earned_nonneg settings (seconds := one.second - first) (by omega)
  have : ([one.verdict].count .Send + max new.balance.val 0 : Int) ≤ settings.responses_per_second.val := by omega
  rw [List.map_singleton]
  linarith

/-- The clock goes forward from the last call to this one. -/
private theorem spent_next {last : Asked} (isLast : last ∈ calls.getLast?) (forward : Forward (calls ++ [one])) : last.second ≤ one.second :=
  (List.pairwise_append.mp forward).2.2 last (List.mem_of_getLast? isLast) one (by simp)

private theorem spent_refilled (limited : settings.responses_per_second.val ≠ 0) (before : Spent settings first calls old)
    (forward : Forward (calls ++ [one])) (counted : Refilled settings old one.second one.verdict new) :
    Spent settings first (calls ++ [one]) new := by
  obtain ⟨last, isLast, early, late, spent⟩ := before
  have next := spent_next isLast forward
  have second := counted.second
  refine ⟨one, by simp, by omega, by omega, ?_⟩
  have := earned_nonneg settings (seconds := one.second - last.second - 1)
    (by have := counted.moved; omega)
  have : 0 ≤ max old.balance.val 0 := le_max_right _ _
  rw [counted.balance, max_eq_left (by omega), List.map_append, List.count_append, List.map_singleton, counted.sent, List.count_singleton_self]
  push_cast
  linarith

private theorem spent_earned (before : Spent settings first calls old) (forward : Forward (calls ++ [one]))
    (counted : Earned settings old one.second one.verdict new) : Spent settings first (calls ++ [one]) new := by
  obtain ⟨last, isLast, early, late, spent⟩ := before
  have next := spent_next isLast forward
  have second := counted.second
  have back := counted.back
  refine ⟨one, by simp, by omega, by omega, ?_⟩
  have := earned_nonneg settings (seconds := one.second - last.second - (new.second.val - old.second.val))
    (by omega)
  have := earned_nonneg settings (seconds := one.second - last.second) (by omega)
  have : old.balance.val ≤ max old.balance.val 0 := le_max_left _ _
  have : 0 ≤ max old.balance.val 0 := le_max_right _ _
  rw [List.map_append, List.count_append, List.map_singleton]
  push_cast
  by_cases sent : one.verdict = .Send
  · obtain ⟨balance, whole⟩ := counted.debited.sent sent
    rw [sent, List.count_singleton_self, max_eq_left whole]
    push_cast
    linarith
  · rw [max_eq_right (counted.debited.held sent).le, List.count_eq_zero (l := [one.verdict]) |>.mpr (by simpa using Ne.symm sent)]
    push_cast
    linarith

/-- In a part of a run with a clock that goes forward, a network that has asked and kept its account has got no more than the rate allows. -/
private theorem Story.spent (keeps : Keeps settings keep) (limited : settings.responses_per_second.val ≠ 0) (some : accounts ≠ 0)
    {address : Address} :
    ∀ {part rows}, Story settings keep accounts (asked ++ part) rows → (asked ++ part).length < 2 ^ 64 → Forward part →
      (∀ one ∈ part, first ≤ one.second) →
      (∀ others, others <:+: part → (∀ one ∈ others, networkOf settings one.client.address ≠ networkOf settings address) →
        networksIn settings others < accounts) →
      own settings (networkOf settings address) part = [] ∨
        ∃ row ∈ rows, Holds (keep address) row ∧ Spent settings first (own settings (networkOf settings address) part) row := by
  intro part
  induction part using List.reverseRecOn with
  | nil => exact fun _ _ _ _ _ => .inl rfl
  | append_singleton part one ih =>
    intro rows' story counted forward inTime kept
    rw [← List.append_assoc] at story counted
    obtain ⟨rows, before, counts⟩ := story.last
    have ih := ih before (by simp at counted ⊢; omega) (forward.sublist (List.sublist_append_left _ _))
      (fun one member => inTime one (by simp [member])) fun others within => kept others (within.trans ⟨[], [one], by simp⟩)
    have ownPart : own settings (networkOf settings address) (part ++ [one]) = own settings (networkOf settings address) part ++
        if networkOf settings one.client.address = networkOf settings address then [one] else [] := own_append
    rw [ownPart]
    by_cases same : networkOf settings one.client.address = networkOf settings address
    · have sameKeep := (keeps _ _).mpr same
      rw [ite_eq_left same]
      have forward' : Forward (own settings (networkOf settings address) part ++ [one]) := by
        have := forward.sublist (List.filter_sublist (p := fun one => networkOf settings one.client.address = networkOf settings address))
        rwa [← own, ownPart, ite_eq_left same] at this
      right
      cases counts with
      | @own place old new _ there holds now_ turn sound was =>
        refine ⟨new, List.mem_set (List.getElem?_eq_some_iff.mp there).1 _, sameKeep ▸ now_, ?_⟩
        rcases ih with none | ⟨row, member, holds', spent⟩
        · rw [none]
          exact spent_start limited (inTime one (by simp)) (was.elim (·.sound) (·.sound)) (was.elim (fun full => by have := full.second; omega)
            fun earned => by have := earned.second; have := earned.back; omega)
        · obtain rfl : row = old := by
            obtain ⟨j, there'⟩ := List.mem_iff_getElem?.mp member
            obtain rfl := before.single there' there holds' (sameKeep ▸ holds)
            exact Option.some.inj (there'.symm.trans there)
          exact was.elim (spent_refilled limited spent forward') (spent_earned spent forward')
      | @made place old new _ there none oldest now_ turn full =>
        refine ⟨new, List.mem_set (List.getElem?_eq_some_iff.mp there).1 _, sameKeep ▸ now_, ?_⟩
        rw [ih.resolve_right fun ⟨row, member, holds, _⟩ => none row member (sameKeep ▸ holds)]
        exact spent_start limited (inTime one (by simp)) full.sound ⟨full.second.ge, by have := full.second; omega⟩
      | lost _ last =>
        /- The numbers of the calls have not run out. -/
        obtain ⟨row, member⟩ := List.exists_mem_of_length_pos (before.length ▸ Nat.pos_of_ne_zero some)
        have turn := last row member
        obtain ⟨_, _, _, whole, number, -⟩ := before.used (by simp at counted ⊢; omega) row member (by scalar_tac)
        have := congrArg List.length whole
        simp at counted this
        scalar_tac
    · rw [ite_eq_right same, List.append_nil]
      refine ih.imp_right fun ⟨row, member, holds, spent⟩ => ?_
      rcases before.stays keeps (by simp at counted ⊢; omega) counts member holds same with stays | ⟨later, last, many⟩
      · exact ⟨row, stays, holds, spent⟩
      · /- The calls after the network's last one are all in the part, so they name fewer networks than there are accounts. -/
        obtain ⟨earlier, called, whole, -, isLast, others⟩ := last
        have inPart : later <:+ part := by
          have suffix : later <:+ asked ++ part := ⟨earlier ++ [called], by simp [whole]⟩
          refine (List.suffix_or_suffix_of_suffix suffix (List.suffix_append asked part)).resolve_right fun within => ?_
          obtain ⟨_, isLast, -⟩ := spent
          obtain ⟨inPart, same⟩ := List.mem_filter.mp (List.mem_of_getLast? isLast)
          exact others _ (within.subset inPart) (((keeps _ _).mpr (by simpa using same)).trans holds.2.symm)
        obtain ⟨front, rfl⟩ := inPart
        refine absurd (kept (later ++ [one]) ⟨front, [], by simp⟩ fun other member => ?_) many.not_gt
        rcases List.mem_append.mp member with member | member
        · exact fun same => others other member (((keeps _ _).mpr same).trans holds.2.symm)
        · exact List.mem_singleton.mp member ▸ same

/-- The clause `bounded`. -/
theorem Story.bounded (keeps : Keeps settings keep) (limited : settings.responses_per_second.val ≠ 0) (some : accounts ≠ 0)
    (story : Story settings keep accounts (asked ++ part) rows) (counted : (asked ++ part).length < 2 ^ 64) (forward : Forward part) {last : Nat}
    (time : ∀ one ∈ part, first ≤ one.second ∧ one.second ≤ last) {network : Bool × List Bool}
    (kept : ∀ others, others <:+: part → (∀ one ∈ others, networkOf settings one.client.address ≠ network) → networksIn settings others < accounts) :
    (verdictsFor settings network part).count .Send ≤ allowed settings first last := by
  change ((own settings network part).map Asked.verdict).count .Send ≤ _
  by_cases asks : ∃ one ∈ part, networkOf settings one.client.address = network
  · obtain ⟨one, member, rfl⟩ := asks
    rcases story.spent keeps limited some counted forward (fun one member => (time one member).1) kept with
      none | ⟨row, _, _, called, isLast, -, -, spent⟩
    · simp [none]
    · have inTime := time called (List.mem_of_mem_filter (List.mem_of_getLast? isLast))
      have := earned_nonneg settings (seconds := last - called.second) (by omega)
      have := le_max_right row.balance.val 0
      zify
      rw [allowed_eq (by omega)]
      linarith
  · rw [show own settings network part = [] by simpa [own] using asks]
    simp

end DnsRate
