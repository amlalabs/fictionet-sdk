import StackProofs.Top.Glue.PollNetTraceUdpEnds

/-! Locate each UDP ending in the full ordered crossing history. -/

set_option autoImplicit false

namespace StackGlue.Poll

private def AtFilterPosition {A B : Type} (f : A → Option B) (xs : List A)
    (rank : Nat) (result : B) (i : Nat) : Prop :=
  ∃ item, xs[i]? = some item ∧ f item = some result ∧ ((xs.take i).filterMap f).length = rank

private theorem atFilterPosition_succ {A B : Type} {f : A → Option B} {head : A} {tail : List A}
    {i k : Nat} {b : B} :
    AtFilterPosition f (head :: tail) k b (i + 1) ↔
      ∃ j, AtFilterPosition f tail j b i ∧
        (match f head with | none => j | some _ => j + 1) = k := by
  constructor
  · rintro ⟨item, found, mapped, rank⟩
    exact ⟨_, ⟨item, found, mapped, rfl⟩, by
      simp only [List.take_succ_cons, List.filterMap_cons] at rank
      cases eq : f head <;> simpa only [eq, List.length_cons] using rank⟩
  · rintro ⟨_, ⟨item, found, mapped, rfl⟩, rank⟩
    exact ⟨item, found, mapped, by
      simp only [List.take_succ_cons, List.filterMap_cons]
      cases eq : f head <;> simpa only [eq, List.length_cons] using rank⟩

private theorem filterMap_position {A B : Type} (f : A → Option B) (xs : List A)
    {k : Nat} {b : B} (found : (xs.filterMap f)[k]? = some b) :
    ∃! i, AtFilterPosition f xs k b i := by
  induction xs generalizing k with
  | nil => simp at found
  | cons head tail ih =>
    cases mapped : f head with
    | none =>
      rw [List.filterMap_cons, mapped] at found
      obtain ⟨i, here, unique⟩ := ih found
      refine ⟨i + 1, atFilterPosition_succ.mpr ⟨_, here, by rw [mapped]⟩, ?_⟩
      intro other atOther
      cases other with
      | zero =>
        obtain ⟨_, eq, output, _⟩ := atOther
        cases Option.some.inj eq
        simp [mapped] at output
      | succ j =>
        obtain ⟨_, occurrence, rank⟩ := atFilterPosition_succ.mp atOther
        simp only [mapped] at rank
        subst_vars
        exact congrArg Nat.succ (unique _ occurrence)
    | some first =>
      cases k with
      | zero =>
        rw [List.filterMap_cons, mapped] at found
        have same := Option.some.inj found
        subst b
        refine ⟨0, ⟨head, rfl, mapped, rfl⟩, ?_⟩
        intro other atOther
        cases other with
        | zero => rfl
        | succ j =>
          obtain ⟨_, occurrence, rank⟩ := atFilterPosition_succ.mp atOther
          simp [mapped] at rank
      | succ k =>
        rw [List.filterMap_cons, mapped, List.getElem?_cons_succ] at found
        obtain ⟨i, here, unique⟩ := ih found
        refine ⟨i + 1, atFilterPosition_succ.mpr ⟨_, here, by rw [mapped]⟩, ?_⟩
        intro other atOther
        cases other with
        | zero =>
          obtain ⟨_, _, _, rank⟩ := atOther
          change 0 = k + 1 at rank
          omega
        | succ j =>
          obtain ⟨rank, occurrence, same⟩ := atFilterPosition_succ.mp atOther
          have eq : rank = k := by simpa only [mapped, Nat.add_right_cancel_iff] using same
          subst rank
          exact congrArg Nat.succ (unique _ occurrence)

/-- A position in the full crossing list, with its rank among the finishing
items. Equal reports or equal written units still occupy different positions. -/
def PublicUdpHistoryItem.FinishAt (crossed : List PublicUdpHistoryItem)
    (rank : Nat) (finish : UdpFinish) (index : Nat) : Prop :=
  AtFilterPosition PublicUdpHistoryItem.finish crossed rank finish index

theorem PublicUdpHistoryItem.FinishAt.append {crossed more : List PublicUdpHistoryItem}
    {rank index : Nat} {finish : UdpFinish} (at_ : FinishAt crossed rank finish index) :
    FinishAt (crossed ++ more) rank finish index := by
  obtain ⟨item, found, mapped, rankEq⟩ := at_
  have inside := (List.getElem?_eq_some_iff.mp found).1
  exact ⟨item, by rw [List.getElem?_append_left inside]; exact found, mapped,
    by rw [List.take_append_of_le_length (Nat.le_of_lt inside)]; exact rankEq⟩

/-- An occurrence in a newly appended phase is shifted by the number of
previous crossing items, and its finish rank by the number of previous ends. -/
theorem PublicUdpHistoryItem.FinishAt.prepend {crossed : List PublicUdpHistoryItem}
    (earlier : List PublicUdpHistoryItem)
    {rank index : Nat} {finish : UdpFinish} (at_ : FinishAt crossed rank finish index) :
    FinishAt (earlier ++ crossed) ((earlier.filterMap PublicUdpHistoryItem.finish).length + rank)
      finish (earlier.length + index) := by
  obtain ⟨item, found, mapped, rankEq⟩ := at_
  refine ⟨item, ?_, mapped, ?_⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact found
  · rw [List.take_length_add_append, List.filterMap_append, List.length_append, rankEq]

/-- For an ended ordinal, the reached crossing contains a unique original
position for the exact report or written unit shown by that outcome. -/
theorem UdpEndsRead.at_crossing {accepted : List PublicUdpOrdinalEntry}
    {ended : List (Nat × UdpOutcome)} {crossed : List PublicUdpHistoryItem}
    (reads : UdpEndsRead accepted ended crossed) {rank id : Nat} {outcome : UdpOutcome}
    (here : ended[rank]? = some (id, outcome)) :
    ∃ entry finish, accepted[id]? = some entry ∧ outcome.Shown entry.accepted finish ∧
      ∃! index, PublicUdpHistoryItem.FinishAt crossed rank finish index := by
  obtain ⟨entry, finish, acceptedAt, finished, shown⟩ := reads.at_ here
  exact ⟨entry, finish, acceptedAt, shown, filterMap_position _ _ finished⟩

#print axioms PublicUdpHistoryItem.FinishAt.append
#print axioms UdpEndsRead.at_crossing
#print axioms PublicUdpHistoryItem.FinishAt.prepend

end StackGlue.Poll
