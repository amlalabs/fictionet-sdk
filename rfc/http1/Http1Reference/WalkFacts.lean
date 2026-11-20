import Http1Reference.Decoder

/-!
# Two consequences of `walk_spec` (RFC 9112 2.2, 6.3, 9.3)

What the obligations need from the walk: when it reports no stop on an open
connection, no prefix of the octets stops and the report is the one on all of
them; and when the report first stops at a prefix, the walk returns that
prefix's events, with the octets after it as what follows the message.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-- A walk over an open connection that reports no stop: no prefix of the octets
stops, and the report is the one on all of them. -/
theorem walk_open_none (open_ end_ : Bytes → Report) (input : Bytes)
    (h : (walk open_ end_ .open [] input).stop = none) :
    (∀ q, q <+: input → (open_ q).stop = none) ∧
      walk open_ end_ .open [] input = open_ input := by
  rcases walk_spec open_ end_ .open [] input with ⟨pre, post, a, _, _, _, hw⟩ | ⟨hq, hw⟩
  · rw [hw] at h
    cases h
  · exact ⟨fun q hp => by simpa using hq q hp, by simpa using hw⟩

/-- A walk over octets whose report first stops at the prefix `p`: that prefix's
events, and what follows it with the octets after `p`. -/
theorem walk_first_stop (open_ end_ : Bytes → Report) (conn : ConnEnd) (p rest : Bytes)
    (a : After) (hs : (open_ p).stop = some a)
    (hn : ∀ q, q <+: p → q ≠ p → (open_ q).stop = none) :
    walk open_ end_ conn [] (p ++ rest) = ⟨(open_ p).events, some (afterAppend rest a)⟩ := by
  rcases walk_spec open_ end_ conn [] (p ++ rest) with ⟨pre, post, b, hr, hb, hq, hw⟩ | ⟨hq, _⟩
  · rw [List.nil_append] at hb
    have hpre : pre = p := by
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append pre post)
        (hr ▸ List.prefix_append p rest) with hpp | hpp
      · apply Classical.byContradiction
        intro hne
        rw [hn pre hpp hne] at hb
        cases hb
      · apply Classical.byContradiction
        intro hne
        have hnone := hq p hpp (fun e => hne e.symm)
        rw [List.nil_append, hs] at hnone
        cases hnone
    subst hpre
    rw [hs] at hb
    cases hb
    rw [hw, List.nil_append, List.append_cancel_left hr]
  · have hnone := hq p (List.prefix_append p rest)
    rw [List.nil_append, hs] at hnone
    cases hnone

end Http1Spec.Ref
