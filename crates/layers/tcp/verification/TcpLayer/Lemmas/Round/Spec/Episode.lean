import TcpProtoSpec.Endpoint
import TcpLayer.Lemmas.LossRec7OfRound

/-! # TcpLayerTopRoundSpecEpisode: a loss episode and the log position that opened it

`lossEpisodeStart` names the active loss episode by the position of the loss detection that
opened it. Here: how the episode and its opening move across one entry, that the opening lies
inside the log, and that two prefixes with the same opening are in the same episode
(`lossEpisode_eq_of_start_eq`), so a round's budget is the active episode's. -/

namespace TcpLayerTopRoundSpec

open TcpProtoSpec
open TcpLayerTopLossRec7OfRound (prefixes_snoc')

set_option autoImplicit false

variable {Message : Type}

/-- Across one entry the active episode is kept, ends, or is opened by a loss detection. -/
theorem lossEpisode_snoc_fst (a : Agreed) (tr : List (Entry Message)) (e : Entry Message) :
    (lossEpisode a (tr ++ [e])).1 = (lossEpisode a tr).1 ∨
      ((lossEpisode a tr).1.isSome = true ∧ (lossEpisode a (tr ++ [e])).1 = none) ∨
      ((lossEpisode a tr).1 = none ∧ (∃ t y, e = .lossDetected t y) ∧
        (lossEpisode a (tr ++ [e])).1.isSome = true) := by
  unfold lossEpisode
  rw [prefixes_snoc', List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (none, none) (prefixes tr) = acc
  obtain ⟨a1, a2⟩ := acc
  cases e with
  | lossDetected t y =>
    cases a1 with
    | none => right; right; exact ⟨rfl, ⟨t, y, rfl⟩, rfl⟩
    | some ep => left; rfl
  | sent x m =>
    left
    dsimp only
    cases a1 <;> cases a2 <;> (first | rfl | (dsimp only; (repeat' split) <;> rfl))
  | received x m =>
    dsimp only
    cases a1 with
    | none =>
      left
      cases a2 <;> (first | rfl | (dsimp only; (repeat' split) <;> rfl))
    | some ep =>
      dsimp only
      split
      · right; left
        refine ⟨rfl, ?_⟩
        split <;> rfl
      · left; rfl
  | timerExpired t =>
    cases a1 with
    | none => left; rfl
    | some ep => right; left; exact ⟨rfl, rfl⟩
  | _ => left; rfl

/-- The opening is kept by an entry before and after which an episode is active. -/
theorem lossEpisodeStart_snoc_some (a : Agreed) (tr : List (Entry Message)) (e : Entry Message)
    (h0 : (lossEpisode a tr).1.isSome = true)
    (h1 : (lossEpisode a (tr ++ [e])).1.isSome = true) :
    lossEpisodeStart a (tr ++ [e]) = lossEpisodeStart a tr := by
  unfold lossEpisodeStart
  simp only [h0, h1, ↓reduceIte]
  rw [prefixes_snoc', List.filter_append]
  have hne : (lossEpisode a tr).1 ≠ none := fun h => by rw [h] at h0; cases h0
  cases e <;> simp [hne]

/-- A loss detection outside an episode opens one at its own position. -/
theorem lossEpisodeStart_snoc_open (a : Agreed) (tr : List (Entry Message)) (t : Nat) (y : UInt32)
    (h0 : (lossEpisode a tr).1 = none)
    (h1 : (lossEpisode a (tr ++ [.lossDetected t y])).1.isSome = true) :
    lossEpisodeStart a (tr ++ [.lossDetected t y]) = some tr.length := by
  unfold lossEpisodeStart
  simp only [h1, ↓reduceIte]
  rw [prefixes_snoc', List.filter_append]
  simp [h0]

/-- The opening of the active episode is a position of the log. -/
theorem lossEpisodeStart_lt (a : Agreed) :
    ∀ (tr : List (Entry Message)) (q : Nat), lossEpisodeStart a tr = some q → q < tr.length := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro q h; simp [lossEpisodeStart, lossEpisode, prefixes, prefixesAux] at h
  | append_singleton tr e ih =>
    intro q h
    have hsome : (lossEpisode a (tr ++ [e])).1.isSome = true := by
      by_contra hn
      unfold lossEpisodeStart at h
      simp [hn] at h
    rw [List.length_append, List.length_singleton]
    rcases lossEpisode_snoc_fst a tr e with heq | ⟨-, hnone⟩ | ⟨hnone, ⟨t, y, rfl⟩, -⟩
    · rw [lossEpisodeStart_snoc_some a tr e (by rw [← heq]; exact hsome) hsome] at h
      have := ih q h
      omega
    · rw [hnone] at hsome; cases hsome
    · rw [lossEpisodeStart_snoc_open a tr t y hnone hsome] at h
      cases h
      omega

/-- **Two prefixes with the same opening are in the same episode.** -/
theorem lossEpisode_eq_of_start_eq (a : Agreed) :
    ∀ (tr : List (Entry Message)) (k : Nat), k ≤ tr.length →
      (lossEpisode a tr).1.isSome = true →
      lossEpisodeStart a (tr.take k) = lossEpisodeStart a tr →
      (lossEpisode a (tr.take k)).1 = (lossEpisode a tr).1 := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro k _ _ _; simp
  | append_singleton tr e ih =>
    intro k hk hsome hstart
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ tr.length := by omega
      rw [List.take_append_of_le_length hle] at hstart ⊢
      rcases lossEpisode_snoc_fst a tr e with heq | ⟨-, hnone⟩ | ⟨hnone, ⟨t, y, rfl⟩, -⟩
      · have h0 : (lossEpisode a tr).1.isSome = true := by rw [← heq]; exact hsome
        rw [lossEpisodeStart_snoc_some a tr e h0 hsome] at hstart
        rw [heq]
        exact ih k hle h0 hstart
      · rw [hnone] at hsome; cases hsome
      · rw [lossEpisodeStart_snoc_open a tr t y hnone hsome] at hstart
        have := lossEpisodeStart_lt a (tr.take k) tr.length hstart
        rw [List.length_take] at this
        omega
    · have : (tr ++ [e]).take (tr.length + 1) = tr ++ [e] := by
        rw [← List.length_singleton (a := e), ← List.length_append, List.take_length]
      rw [this]

/-- With an episode active, the opening is some position. -/
theorem lossEpisodeStart_isSome (a : Agreed) :
    ∀ tr : List (Entry Message), (lossEpisode a tr).1.isSome = true →
      (lossEpisodeStart a tr).isSome = true := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro h; simp [lossEpisode, prefixes, prefixesAux] at h
  | append_singleton tr e ih =>
    intro hsome
    rcases lossEpisode_snoc_fst a tr e with heq | ⟨-, hnone⟩ | ⟨hnone, ⟨t, y, rfl⟩, -⟩
    · have h0 : (lossEpisode a tr).1.isSome = true := by rw [← heq]; exact hsome
      rw [lossEpisodeStart_snoc_some a tr e h0 hsome]
      exact ih h0
    · rw [hnone] at hsome; cases hsome
    · rw [lossEpisodeStart_snoc_open a tr t y hnone hsome]; rfl

/-- Outside an episode there is no opening. -/
theorem lossEpisodeStart_none (a : Agreed) (tr : List (Entry Message))
    (h : (lossEpisode a tr).1 = none) : lossEpisodeStart a tr = none := by
  unfold lossEpisodeStart
  simp [h]

/-- With an opening, an episode is active. -/
theorem lossEpisode_isSome_of_start (a : Agreed) (tr : List (Entry Message)) {q : Nat}
    (h : lossEpisodeStart a tr = some q) : (lossEpisode a tr).1.isSome = true := by
  cases hn : (lossEpisode a tr).1 with
  | none => rw [lossEpisodeStart_none a tr hn] at h; cases h
  | some ep => rfl

/-- A `.sent` entry keeps the active episode. -/
theorem lossEpisode_snoc_sent_fst (a : Agreed) (tr : List (Entry Message)) (x : Tx)
    (m : SendMore) : (lossEpisode a (tr ++ [.sent x m])).1 = (lossEpisode a tr).1 := by
  unfold lossEpisode
  rw [prefixes_snoc', List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (none, none) (prefixes tr) = acc
  obtain ⟨a1, a2⟩ := acc
  dsimp only
  cases a1 <;> cases a2 <;> (first | rfl | (dsimp only; (repeat' split) <;> rfl))

/-- A `.sent` entry keeps the episode's opening. -/
theorem lossEpisodeStart_snoc_sent (a : Agreed) (tr : List (Entry Message)) (x : Tx)
    (m : SendMore) : lossEpisodeStart a (tr ++ [.sent x m]) = lossEpisodeStart a tr := by
  have heq := lossEpisode_snoc_sent_fst a tr x m
  cases h0 : (lossEpisode a tr).1 with
  | none =>
    rw [lossEpisodeStart_none a tr h0, lossEpisodeStart_none a _ (by rw [heq]; exact h0)]
  | some ep =>
    exact lossEpisodeStart_snoc_some a tr _ (by rw [h0]; rfl) (by rw [heq, h0]; rfl)

/-- The opening after more entries: the same, none, or a position at or past the old end. -/
theorem lossEpisodeStart_append_cases (a : Agreed) (tr : List (Entry Message)) :
    ∀ es : List (Entry Message),
      lossEpisodeStart a (tr ++ es) = lossEpisodeStart a tr ∨
        lossEpisodeStart a (tr ++ es) = none ∨
        ∃ q, lossEpisodeStart a (tr ++ es) = some q ∧ tr.length ≤ q := by
  intro es
  induction es using List.reverseRecOn with
  | nil => left; rw [List.append_nil]
  | append_singleton es e ih =>
    rw [← List.append_assoc]
    rcases lossEpisode_snoc_fst a (tr ++ es) e with heq | ⟨-, hnone⟩ | ⟨hnone, ⟨t, y, rfl⟩, hsome⟩
    · cases h0 : (lossEpisode a (tr ++ es)).1 with
      | none =>
        right; left
        exact lossEpisodeStart_none a _ (by rw [heq]; exact h0)
      | some ep =>
        rw [lossEpisodeStart_snoc_some a (tr ++ es) e (by rw [h0]; rfl) (by rw [heq, h0]; rfl)]
        exact ih
    · right; left; exact lossEpisodeStart_none a _ hnone
    · right; right
      refine ⟨(tr ++ es).length, lossEpisodeStart_snoc_open a (tr ++ es) t y hnone hsome, ?_⟩
      rw [List.length_append]; omega

end TcpLayerTopRoundSpec
