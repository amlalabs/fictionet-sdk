import Http1Reference.Client

/-!
# The reference decoder (RFC 9112 2.2, 6.3, 9.3, 9.5)

`requestOpen` and `responseOpen` give the report for a run of octets as a
whole. A decoder over a stream reads on only while its report says the message
needs more octets. `refDec` is that decoder: it walks the octets, and the report
is the one at the first octet at which the report stops; the octets after it
are what follows the message, or are never read when the stop is a close.

So the report on `input` is a function of the octets up to the stop and of
nothing after them, which is what a decoder stepped over the stream can
compute, in any segmentation. The Rust decoder is proved equal to this: its
state after `k` octets determines the report on the first `k`.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

/-- Walk the octets: `seen` are read, `rest` are to come. Stop at the first
report that stops; at the end of the octets, the report so far if the
connection is open, else the report for the end of the stream. -/
def walk (open_ end_ : Bytes → Report) (conn : ConnEnd) : Bytes → Bytes → Report
  | seen, [] =>
    match (open_ seen).stop with
    | some a => ⟨(open_ seen).events, some a⟩
    | none => if conn = .open then open_ seen else end_ seen
  | seen, x :: more =>
    match (open_ seen).stop with
    | some a => ⟨(open_ seen).events, some (afterAppend (x :: more) a)⟩
    | none => walk open_ end_ conn (seen ++ [x]) more

/-- The reference decoder. -/
def refDec : Decoder where
  read cfg side input conn :=
    match side with
    | .request => walk (requestOpen cfg) (requestEnd cfg) conn [] input
    | .response method _ => walk (responseOpen cfg method) (responseEnd cfg method) conn [] input

/-- No octets after the message: what follows it is unchanged. -/
theorem afterAppend_nil (a : After) : afterAppend [] a = a := by
  cases a <;> simp [afterAppend]

/-- What the walk returns: the report at the first prefix that stops, with the
octets after it; or, when no prefix stops, the report on all of them. -/
theorem walk_spec (open_ end_ : Bytes → Report) (conn : ConnEnd) (seen rest : Bytes) :
    (∃ pre post a, rest = pre ++ post ∧ (open_ (seen ++ pre)).stop = some a ∧
      (∀ q, q <+: pre → q ≠ pre → (open_ (seen ++ q)).stop = none) ∧
      walk open_ end_ conn seen rest =
        ⟨(open_ (seen ++ pre)).events, some (afterAppend post a)⟩) ∨
    ((∀ q, q <+: rest → (open_ (seen ++ q)).stop = none) ∧
      walk open_ end_ conn seen rest =
        if conn = .open then open_ (seen ++ rest) else end_ (seen ++ rest)) := by
  induction rest generalizing seen with
  | nil =>
    cases h : (open_ seen).stop with
    | some a =>
      refine Or.inl ⟨[], [], a, rfl, by simpa using h, ?_, ?_⟩
      · intro q hq hne
        exact absurd (List.prefix_nil.mp hq) hne
      · simp [walk, h, afterAppend_nil]
    | none =>
      refine Or.inr ⟨?_, ?_⟩
      · intro q hq
        rw [List.prefix_nil.mp hq]
        simpa using h
      · simp [walk, h]
  | cons x more ih =>
    cases h : (open_ seen).stop with
    | some a =>
      refine Or.inl ⟨[], x :: more, a, rfl, by simpa using h, ?_, ?_⟩
      · intro q hq hne
        exact absurd (List.prefix_nil.mp hq) hne
      · simp [walk, h]
    | none =>
      have hw : walk open_ end_ conn seen (x :: more) =
          walk open_ end_ conn (seen ++ [x]) more := by
        simp [walk, h]
      rcases ih (seen ++ [x]) with ⟨pre, post, a, hr, hs, hq, hwk⟩ | ⟨hq, hwk⟩
      · refine Or.inl ⟨x :: pre, post, a, by simp [hr], by simpa using hs, ?_, ?_⟩
        · intro q hq' hne
          cases q with
          | nil => simpa using h
          | cons y q' =>
            obtain ⟨hy, hp⟩ := List.cons_prefix_cons.mp hq'
            subst hy
            have hn := hq q' hp (fun e => hne (by rw [e]))
            simpa using hn
        · rw [hw, hwk]
          simp
      · refine Or.inr ⟨?_, ?_⟩
        · intro q hq'
          cases q with
          | nil => simpa using h
          | cons y q' =>
            obtain ⟨hy, hp⟩ := List.cons_prefix_cons.mp hq'
            subst hy
            have hn := hq q' hp
            simpa using hn
        · rw [hw, hwk]
          simp

end Http1Spec.Ref
