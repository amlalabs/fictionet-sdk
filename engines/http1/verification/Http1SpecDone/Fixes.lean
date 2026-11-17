import Http1EngineSpec

/-!
# Spec fixes made for the spec-done checks: the old forms

Each fix to `Http1EngineSpec` made while proving the spec-done theorems keeps
its old form here, as a theorem the fixed spec rejects or implies.

## A 205 response with a nonzero fixed length (RFC 9110 15.3.6)

"a server MUST NOT generate content in a 205 response", and it frames the
response with `Content-Length: 0`, with chunked and a zero-length chunk, or by
closing after the header section. `Move.serverFinal` let the application start
a 205 with `kind = .length n`, `n > 0`. `startResponse` then forbids content
(`contentAllowed := false`) while `CanEnd` asks for `n` octets, so no content
and no end of body could follow: only closing left that write state
(`old_205_body_stuck`). `Move.serverFinal` now refuses that kind for a 205, and
every body it starts can take content or end (`serverFinal_body_leaves`).
-/

namespace HttpSpec.SpecDone

open HttpSpec

set_option autoImplicit false

/-- What `startResponse` wrote for a 205 with a nonzero fixed length: a body
that allows no content and has none. -/
theorem old_205_state (s : State) (e : Exchange) (rest : List Exchange) (r : Response) (n : Nat)
    (h : r.status = 205) :
    ∃ w, (startResponse s e rest r (.length (n + 1))).write = .body w ∧
      w.kind = .length (n + 1) ∧ w.count = 0 ∧ w.contentAllowed = false := by
  refine ⟨{ exchange := e, kind := .length (n + 1), closing := closesResponse e r (.length (n + 1)), finalResponse := true, contentAllowed := r.status != 205 }, ?_, rfl, rfl, ?_⟩
  · simp only [startResponse, emptyBody]
    rfl
  · simp [h]

/-- The old form: in that write state no content and no end of body is a move,
for either side. Only closing leaves it (RFC 9110 15.3.6). -/
theorem old_205_body_stuck (cfg : Config) (facts : ApplicationFacts) (s : State) (w : Sending)
    (n : Nat) (hw : s.write = .body w) (hk : w.kind = .length (n + 1)) (hc : w.count = 0)
    (ha : w.contentAllowed = false) :
    (∀ d t, ¬ Move cfg facts s (.app (.content d)) t) ∧
    (∀ tr t, ¬ Move cfg facts s (.app (.finish tr)) t) := by
  constructor
  · intro d t hm
    cases hm with
    | sendData w' _ hw' ha' =>
      rw [hw] at hw'
      cases hw'
      rw [ha] at ha'
      cases ha'
  · intro tr t hm
    cases hm with
    | sendEnd w' _ hw' he =>
      rw [hw] at hw'
      cases hw'
      rw [hk, hc] at he
      exact absurd he.1 (by omega)
    | sendCloseDelimitedEnd w' _ hw' hcd =>
      rw [hw] at hw'
      cases hw'
      rw [hk] at hcd
      cases hcd

/-- The fixed form, on kinds: a body `Move.serverFinal` starts ends with no
content (chunked), runs to the close, or takes an octet of content. -/
theorem serverFinal_kind_leaves (r : Response) (kind : BodyKind) (h1 : kind ≠ .tunnel)
    (h2 : kind ≠ .switched) (he : emptyBody kind = false)
    (h205 : r.status = 205 → ∀ n, kind = .length n → n = 0) :
    CanEnd kind 0 [] ∨ closeDelimited kind = true ∨
      ((r.status != 205) = true ∧ CanTakeData kind 0 1) := by
  cases kind with
  | none => simp [emptyBody] at he
  | length n =>
    cases n with
    | zero => simp [emptyBody] at he
    | succ n =>
      refine .inr (.inr ⟨?_, by simp [CanTakeData]⟩)
      simp only [bne_iff_ne, ne_eq]
      intro hs
      exact absurd (h205 hs (n + 1) rfl) (by omega)
  | chunked _ => exact .inl (by simp [CanEnd])
  | untilClose _ => exact .inr (.inl rfl)
  | untilCloseOpaque => exact .inr (.inl rfl)
  | tunnel => exact absurd rfl h1
  | switched => exact absurd rfl h2

/-- The fixed form, on moves: in the write state `startResponse` makes for a
final response with a body, the application can end the body or send an octet
of it (queue room aside). -/
theorem serverFinal_body_leaves (cfg : Config) (facts : ApplicationFacts) (s : State)
    (w : Sending) (r : Response) (hs : s.server = true) (hw : s.write = .body w)
    (hc : w.count = 0) (ha : w.contentAllowed = (r.status != 205)) (h1 : w.kind ≠ .tunnel)
    (h2 : w.kind ≠ .switched) (he : emptyBody w.kind = false)
    (h205 : r.status = 205 → ∀ n, w.kind = .length n → n = 0) :
    (∃ t, Move cfg facts s (.app (.finish [])) t) ∨
      ∃ x t, Move cfg facts s (.app (.content [x])) t := by
  rcases serverFinal_kind_leaves r w.kind h1 h2 he h205 with h | h | ⟨h, hd⟩
  · exact .inl ⟨_, .sendEnd s w [] hw (hc ▸ h) (fun hf => by rw [hs] at hf; cases hf)⟩
  · exact .inl ⟨_, .sendCloseDelimitedEnd s w hs hw h⟩
  · exact .inr ⟨0, _, .sendData s w [0] hw (ha.trans h) (hc ▸ hd)⟩

#print axioms old_205_body_stuck
#print axioms serverFinal_body_leaves

end HttpSpec.SpecDone
