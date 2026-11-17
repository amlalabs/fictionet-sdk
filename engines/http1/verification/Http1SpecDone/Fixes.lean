import Http1Satisfiable.Feeds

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

/-! ## A client decoder that stops inside a response body (RFC 9112 8, 9.5)

`Http1Spec.Interface.ResponseReportOk` lets a client's decoder stop inside a
body with no event that ends or breaks it: it gave up on a trailer section or a
size it will not hold (`ClientOutcome.abort`), or it found the chunked coding
broken. The earlier `CodecFeeds` gave the engine an input for a stopped report
only when the stream had ended, so with the stream open the engine stayed in
`.body` on a connection its decoder had stopped reading: the two specs
disagreed, and nothing from below left that read state. The feed now ends with
`.brokenBody .incomplete`, which `Move.bodyFailure` takes: the response is
recorded incomplete and the client closes.
-/

open Http1Spec.Interface HttpSpec.Interface

/-- The earlier `CodecFeeds`: nothing follows a report's events while the
stream is open. -/
def CodecFeedsOld (dcfg : DecoderConfig) (dec : Decoder) (server : Bool) (side : Option Side)
    (bytes : Bytes) (conn : Http1Spec.ConnEnd) (inputs : List Input) : Prop :=
  match side with
  | some side =>
    let rep := dec.read dcfg side bytes conn
    ∃ blanks cut evs eof, blanks ≤ dcfg.choices.emptyLinesBefore server ∧
      Recut rep.events cut ∧ Http1Spec.Each2 (CodecInput side) cut evs ∧
      (if conn ≠ .open ∧ rep.stop = some .close then
        ∃ i, EofInput conn (rep.events.isEmpty && !bytes.isEmpty) i ∧ eof = [i]
       else eof = []) ∧
      inputs = List.replicate blanks .blank ++ evs ++ eof
  | none =>
    (bytes ≠ [] ∧ inputs = [.extra bytes]) ∨
    (bytes = [] ∧ conn ≠ .open ∧ ∃ i, EofInput conn false i ∧ inputs = [i])

/-- The fixed feed is the earlier one unless the decoder stopped inside a
response body with the stream open. -/
theorem feeds_iff_old {dcfg : DecoderConfig} {dec : Decoder} {server : Bool} {side : Option Side}
    {bytes : Bytes} {conn : Http1Spec.ConnEnd} {ins : List Input}
    (hside : side ≠ none)
    (h : ∀ sd, side = some sd → conn = .open → ¬ ((dec.read dcfg sd bytes conn).stop = some .close ∧
      stoppedInBody sd (dec.read dcfg sd bytes conn).events = true)) :
    CodecFeeds dcfg dec server side bytes conn ins ↔
      CodecFeedsOld dcfg dec server side bytes conn ins := by
  cases side with
  | none => exact False.elim (hside rfl)
  | some sd =>
    unfold CodecFeeds CodecFeedsOld
    dsimp only
    by_cases hc : conn ≠ .open ∧ (dec.read dcfg sd bytes conn).stop = some .close
    · simp only [ite_eq_left hc]
    · have h2 : ¬ ((dec.read dcfg sd bytes conn).stop = some .close ∧
          stoppedInBody sd (dec.read dcfg sd bytes conn).events = true) :=
        fun h2 => hc ⟨fun ho => h sd rfl ho h2, h2.1⟩
      simp only [hc, h2, ↓reduceIte]

/-- A decoder that stops inside every response body: the head of a chunked
response, one octet of content, then it gives up and closes. -/
def stoppingDecoder (r : Response) : Decoder :=
  ⟨fun _ _ _ _ => ⟨[.responseHead r (.chunked []), .content [1]], some .close⟩⟩

/-- The inputs every cut of that report gives: the head, then content. -/
theorem stopping_inputs {r : Response} {m : Bytes} {fs : List Field} {cut : List Event}
    {evs : List Input} (hrc : Recut [.responseHead r (.chunked []), .content [1]] cut)
    (he2 : Http1Spec.Each2 (CodecInput (.response m fs)) cut evs) :
    ∃ ps : List Bytes, evs = .responseHead r (.chunked []) :: ps.map Input.content := by
  obtain ⟨r', kind, ps, rfl, _⟩ := stopped_inputs (m := m) (fs := fs) (by rfl) hrc he2
  obtain ⟨cut0, rfl, _⟩ := recut_cons_other rfl hrc
  cases he2 with
  | cons hab _ =>
    cases hab
    exact ⟨ps, rfl⟩

/-- The old form: with the stream open, the earlier feed gave the engine the
head and the content of a response its decoder stopped reading, and nothing
after them. -/
theorem old_feed_gives_nothing (dcfg : DecoderConfig) (r : Response) (m : Bytes)
    (fs : List Field) (bytes : Bytes) (ins : List Input)
    (h : CodecFeedsOld dcfg (stoppingDecoder r) false (some (.response m fs)) bytes .open ins) :
    ∃ (b : Nat) (ps : List Bytes),
      ins = List.replicate b .blank ++ .responseHead r (.chunked []) :: ps.map Input.content := by
  obtain ⟨blanks, cut, evs, eof, _, hrc, he2, heof, rfl⟩ := h
  rw [ite_eq_right (by simp)] at heof
  subst heof
  obtain ⟨ps, rfl⟩ := stopping_inputs hrc he2
  exact ⟨blanks, ps, by simp⟩

/-- The fixed form: the feed for that report ends with `.brokenBody
.incomplete`, in every cut. -/
theorem fixed_feed_gives_incomplete (dcfg : DecoderConfig) (r : Response) (m : Bytes)
    (fs : List Field) (bytes : Bytes) (ins : List Input)
    (h : CodecFeeds dcfg (stoppingDecoder r) false (some (.response m fs)) bytes .open ins) :
    ∃ (b : Nat) (ps : List Bytes), ins = List.replicate b .blank ++
      .responseHead r (.chunked []) :: (ps.map Input.content ++ [.brokenBody .incomplete]) := by
  obtain ⟨blanks, cut, evs, eof, _, hrc, he2, heof, rfl⟩ := h
  rw [ite_eq_right (by simp), ite_eq_left (by exact ⟨rfl, rfl⟩)] at heof
  subst heof
  obtain ⟨ps, rfl⟩ := stopping_inputs hrc he2
  exact ⟨blanks, ps, by simp⟩

/-- The fixed feed does give those inputs: the head, the content, then
`.brokenBody .incomplete`. -/
theorem fixed_feed_exists (dcfg : DecoderConfig) (r : Response) (m : Bytes) (fs : List Field)
    (bytes : Bytes) :
    CodecFeeds dcfg (stoppingDecoder r) false (some (.response m fs)) bytes .open
      [.responseHead r (.chunked []), .content [1], .brokenBody .incomplete] := by
  refine ⟨0, [.responseHead r (.chunked []), .content [1]],
    [.responseHead r (.chunked []), .content [1]], [.brokenBody .incomplete], Nat.zero_le _,
    ⟨rfl, ?_⟩, .cons (.responseHead m fs r _) (.cons (.content _ _) .nil), ?_, rfl⟩
  · intro d hd
    simp only [List.mem_cons, reduceCtorEq, Event.content.injEq, List.not_mem_nil, or_false,
      false_or] at hd
    subst hd
    simp
  · rw [ite_eq_right (by simp), ite_eq_left (by exact ⟨rfl, rfl⟩)]

/-- The engine takes the new input in the body it is reading: the response is
recorded incomplete and the connection closed (RFC 9112 8). -/
theorem stopped_body_is_taken (cfg : Config) (facts : ApplicationFacts) (s : State)
    (rd : Receiving) (hs : s.server = false) (hr : s.read = .body rd) :
    ∃ t, Move cfg facts s (.brokenBody .incomplete) t ∧ t.live = false ∧
      UserOut.error rd.exchange.number .incomplete ∈ t.user := by
  refine ⟨_, .bodyFailure s rd .incomplete 400 hr rfl, ?_, ?_⟩ <;>
    simp [failBody, hs, close, emit, cancelRequests]

#print axioms old_205_body_stuck
#print axioms serverFinal_body_leaves
#print axioms feeds_iff_old
#print axioms old_feed_gives_nothing
#print axioms fixed_feed_gives_incomplete
#print axioms fixed_feed_exists
#print axioms stopped_body_is_taken

end HttpSpec.SpecDone
