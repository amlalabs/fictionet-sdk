import LayerJoin.Pair.Merge

/-! # Where an input that a layer took comes from

An input from below was a record, the error of a SEND, or word of a wait; one from above was given from above, or let a held
unit go. What a layer of a pair passed, the pair passed. -/

open fictionet_core

set_option autoImplicit false

namespace Machines.Calls

section Took

variable {B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
  {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}

theorem mem_tookBelow {done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {b : B} (took : b ∈ tookBelow rd done h) :
    (∃ x ∈ came h, ∃ before, b = rd.below before x) ∨
      ∃ t, b ∈ rd.deferred t ∨ b ∈ rd.failed t ∨ b ∈ rd.waiting t := by
  induction h generalizing done with
  | nil => cases took
  | cons e es ih =>
    rcases List.mem_append.mp took with here | later
    · cases e with
      | below x => exact .inl ⟨.record x, by simp, _, List.mem_singleton.mp here⟩
      | unsent f => exact .inl ⟨.never f, by simp, _, List.mem_singleton.mp here⟩
      | deferred t => exact .inr ⟨t, .inl (Option.mem_toList.mp here)⟩
      | failed t => exact .inr ⟨t, .inr (.inl (Option.mem_toList.mp here))⟩
      | waiting t => exact .inr ⟨t, .inr (.inr (Option.mem_toList.mp here))⟩
      | _ => cases here
    · exact (ih later).imp_left fun ⟨x, there, is⟩ => ⟨x, by simp [there], is⟩

theorem mem_tookAbove {done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {w : W} (took : w ∈ tookAbove rd done h) :
    (∃ x ∈ aboves h, ∃ before, w = rd.above before x) ∨ w ∈ rd.released := by
  induction h generalizing done with
  | nil => cases took
  | cons e es ih =>
    rcases List.mem_append.mp took with here | later
    · cases e with
      | above x => exact .inl ⟨x, by simp [aboves, Ev.asAbove], _, List.mem_singleton.mp here⟩
      | released => exact .inr (Option.mem_toList.mp here)
      | _ => cases here
    · refine (ih later).imp_left fun ⟨x, there, is⟩ => ⟨x, ?_, is⟩
      exact List.filterMap_subset _ (List.subset_cons_self e es) there

/-- What came, a layer took, or it is a record that the layer left. -/
theorem mem_tookBelow_of_came {done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {x : Took Bl N} (here : x ∈ came h) :
    (∃ before, rd.below before x ∈ tookBelow rd done h) ∨ ∃ b, x = .record b ∧ .offered b ∈ h := by
  induction h generalizing done with
  | nil => cases here
  | cons e es ih =>
    obtain ⟨e', there, is⟩ := List.mem_filterMap.mp here
    rcases List.mem_cons.mp there with rfl | later
    · cases e' <;> cases is <;> first
        | exact .inl ⟨_, List.mem_cons_self⟩
        | exact .inr ⟨_, rfl, List.mem_cons_self⟩
    · exact (ih (List.mem_filterMap.mpr ⟨e', later, is⟩)).imp (.imp fun _ there => List.mem_append_right _ there)
        (.imp fun _ => .imp_right (List.mem_cons_of_mem _))

/-- The inputs from below of one kind, in order, where only what came gives them, and no record of the kind was left. -/
theorem tookBelow_filterMap {C : Type} {f : B → Option C} {g : Took Bl N → Option C}
    (same : ∀ before x, f (rd.below before x) = g x)
    (other : ∀ t, rd.deferred t = none ∧ (rd.failed t).bind f = none ∧ (rd.waiting t).bind f = none)
    (done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) (record : ∀ b, .offered b ∈ h → g (.record b) = none) :
        (tookBelow rd done h).filterMap f = (came h).filterMap g := by
  have none_ {o : Option B} (no : o.bind f = none) : o.toList.filterMap f = [] := by
    cases o with
    | none => rfl
    | some b => simpa using no
  induction h generalizing done with
  | nil => rfl
  | cons e es ih =>
    replace ih := fun done => ih done fun b here => record b (.tail _ here)
    cases e with
    | offered b => simp [tookBelow, record b (.head _), ih]
    | _ => simp [tookBelow, List.filterMap_cons, same, ih, none_, other]

/-- Two lists that stand for each other have the same items of one kind, where any two that stand for each other have. -/
theorem forall₂_filterMap {α β γ : Type} {R : α → β → Prop} {f : α → Option γ} {g : β → Option γ}
    (same : ∀ x y, R x y → f x = g y) {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    l₁.filterMap f = l₂.filterMap g := by
  induction h with
  | nil => rfl
  | cons r _ ih => rw [List.filterMap_cons, List.filterMap_cons, same _ _ r, ih]

/-- The inputs from above of one kind, in order, where only what was given from above gives them. -/
theorem tookAbove_filterMap {C : Type} {f : W → Option C} {g : Asked Rq Ur Q → Option C}
    (same : ∀ before x, f (rd.above before x) = g x) (other : rd.released.bind f = none)
    (done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : (tookAbove rd done h).filterMap f = (aboves h).filterMap g := by
  have none_ : rd.released.toList.filterMap f = [] := by cases is : rd.released <;> simp_all
  induction h generalizing done with
  | nil => rfl
  | cons e es ih => cases e <;> simp_all [tookAbove, aboves, Ev.asAbove, List.filterMap_cons]

theorem mem_aboves {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {w : Asked Rq Ur Q} : w ∈ aboves h ↔ .above w ∈ h := by
  constructor
  · intro here
    obtain ⟨e, there, is⟩ := List.mem_filterMap.mp here
    cases e <;> cases is
    exact there
  · exact fun here => List.mem_filterMap.mpr ⟨_, here, rfl⟩

theorem mem_ups {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {t : Told Ab A N} : t ∈ ups h ↔ .up t ∈ h := by
  constructor
  · intro here
    obtain ⟨e, there, is⟩ := List.mem_filterMap.mp here
    cases e <;> cases is
    exact there
  · exact fun here => List.mem_filterMap.mpr ⟨_, here, rfl⟩

theorem mem_came_never {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {f : N} : .never f ∈ came h ↔ .unsent f ∈ h := by
  simp only [came, List.mem_filterMap]
  exact ⟨fun ⟨e, there, is⟩ => by cases e <;> cases is; exact there, fun there => ⟨_, there, rfl⟩⟩

/-- The error of a SEND is an input. -/
theorem never_mem_tookBelow {done h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} {f : N} (here : .unsent f ∈ h) :
    ∃ before, rd.below before (.never f) ∈ tookBelow rd done h :=
  (mem_tookBelow_of_came (mem_came_never.mpr here)).resolve_right nofun

end Took

variable {Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₁ Q₂ X₁ X₂ N : Type} {num : layer.Routed Bl} {n₁ n₂ : Aeneas.Std.U8}
  {H : List (Ev Bl (layer.Either Ab₁ Ab₂) (layer.Either Rq₁ Rq₂) (layer.Either Ur₁ Ur₂) Rd (layer.PairRefusal Bl Rf)
    (layer.Either Q₁ Q₂) (layer.Either X₁ X₂) N)}
  {h₁ : List (Ev Bl Ab₁ Rq₁ Ur₁ Rd Rf Q₁ X₁ N)} {h₂ : List (Ev Bl Ab₂ Rq₂ Ur₂ Rd Rf Q₂ X₂ N)}

/-- What the first layer of a pair passed, the pair passed. -/
theorem Merge.first_sublist (merged : Merge num n₁ n₂ H h₁ h₂) :
    (h₁.map (Ev.lift .First .First .First .Refused .First .First)).Sublist H := by
  induction merged with
  | nil => exact .slnil
  | first es _ _ _ ih => rw [List.map_append]; exact ih.append (.refl _)
  | second | neither => exact ‹List.Sublist _ _›.trans (List.sublist_append_left ..)
  | failed t _ ih => rw [List.map_append]; exact ih.append (.refl _)

/-- What the first layer of a pair handed down, the pair handed down. -/
theorem Merge.downs_first (merged : Merge num n₁ n₂ H h₁ h₂) :
    ((downs h₁).map (Item.lift .Refused)).Sublist (downs H) := by
  have passed := merged.first_sublist.filterMap Ev.asDown
  rw [List.filterMap_map] at passed
  rw [downs, List.map_filterMap]
  convert passed using 2 with e
  · cases e <;> rfl
  · rfl

end Machines.Calls
