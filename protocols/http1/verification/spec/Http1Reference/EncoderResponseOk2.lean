import Http1Reference.EncoderResponseOk1

/-!
# What the reference encoder writes after a head (RFC 9112 6.3, 7.1)

The framing rules read backwards for a response (`framing_inv`), the octets
`refEnc` writes for the content pieces and the end of each kind of body
(`message_sound`), and that it refuses none that fit the kind
(`message_complete`).
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace EncResp

/-- The response has no body: RFC 9112 6.3 item 1 or item 2. -/
abbrev NB (m : Bytes) (st : Nat) : Prop :=
  (m = str "HEAD" ∨ isInformational st = true ∨ st = 204 ∨ st = 304) ∨
    (m = str "CONNECT" ∧ isSuccessful st = true)

/-! ## Framing, read backwards -/

theorem cl_value_inv {fs : List Field} {n : Nat}
    (h : ContentLength strictChoices fs (.value n)) :
    ∃ v, combinedValue fs (str "Content-Length") = some v ∧ contentLengthValue v ∧
      n = decValue v := by
  unfold ContentLength at h
  cases hv : combinedValue fs (str "Content-Length") with
  | none =>
    rw [hv] at h
    cases h
  | some v =>
    rw [hv] at h
    rcases h with ⟨hc, he⟩ | ⟨_, ⟨_, _, _, _, _, ⟨ha, _⟩ | ⟨_, he⟩⟩ | ⟨_, he⟩⟩
    · cases he
      exact ⟨v, rfl, hc, rfl⟩
    · exact absurd ha (by decide)
    · cases he
    · cases he

theorem cl_absent_inv {fs : List Field} (h : ContentLength strictChoices fs .absent) :
    combinedValue fs (str "Content-Length") = none := by
  unfold ContentLength at h
  cases hv : combinedValue fs (str "Content-Length") with
  | none => rfl
  | some v =>
    rw [hv] at h
    rcases h with ⟨_, he⟩ | ⟨_, ⟨_, _, _, _, _, ⟨_, he⟩ | ⟨_, he⟩⟩ | ⟨_, he⟩⟩ <;> cases he

/-- RFC 9112 6.3 for a response, under the strict choices: either the response
has no body and its head is the whole message, or its fields give the kind. -/
theorem framing_inv {m : Bytes} {st : Nat} {fs : List Field} {kind : BodyKind}
    (h : Framing strictChoices ⟨false, m, st, fs⟩ (.ok kind)) :
    (NB m st ∧ headOnly kind = true) ∨
    (¬ NB m st ∧
      ((∃ tv tcs, combinedValue fs (str "Transfer-Encoding") = some tv ∧
          countOf fs (str "Content-Length") = 0 ∧ TransferEncodingValue tv tcs ∧
          ((chunkedFinal tcs = true ∧ kind = .chunked tcs.dropLast) ∨
            (chunkedFinal tcs = false ∧ kind = .untilClose tcs))) ∨
       (combinedValue fs (str "Transfer-Encoding") = none ∧
          ((∃ v, combinedValue fs (str "Content-Length") = some v ∧ contentLengthValue v ∧
              kind = .length (decValue v)) ∨
            (combinedValue fs (str "Content-Length") = none ∧ kind = .untilClose []))))) := by
  unfold Framing at h
  dsimp only at h
  by_cases hnb : m = str "HEAD" ∨ isInformational st = true ∨ st = 204 ∨ st = 304
  · rw [ite_eq_left ⟨rfl, hnb⟩] at h
    refine Or.inl ⟨Or.inl hnb, ?_⟩
    split at h
    · cases h
      rfl
    · split at h <;> (cases h; rfl)
  · rw [ite_eq_right (fun h' => hnb h'.2)] at h
    by_cases hc : m = str "CONNECT" ∧ isSuccessful st = true
    · rw [ite_eq_left ⟨rfl, hc⟩] at h
      cases h
      exact Or.inl ⟨Or.inr hc, rfl⟩
    · rw [ite_eq_right (fun h' => hc h'.2)] at h
      refine Or.inr ⟨fun h' => h'.elim hnb hc, ?_⟩
      cases hte : combinedValue fs (str "Transfer-Encoding") with
      | some tv =>
        rw [hte] at h
        dsimp only at h
        refine Or.inl ?_
        rcases h with ⟨_, _, h⟩ | ⟨hcl, ⟨_, h⟩ | ⟨tcs, htv, h⟩⟩
        · cases h
        · split at h
          · rename_i hx
            exact absurd hx.2 (by decide)
          · cases h
        · have hcl0 : countOf fs (str "Content-Length") = 0 := by
            rcases hcl with hcl | hcl
            · exact Nat.eq_zero_of_not_pos hcl
            · exact absurd hcl (by decide)
          refine ⟨tv, tcs, rfl, hcl0, htv, ?_⟩
          cases hcf : chunkedFinal tcs with
          | true =>
            rw [hcf] at h
            simp only [ite_true] at h
            cases h
            exact Or.inl ⟨rfl, rfl⟩
          | false =>
            rw [hcf] at h
            simp only [Bool.false_eq_true, ite_false] at h
            cases h
            exact Or.inr ⟨rfl, rfl⟩
      | none =>
        rw [hte] at h
        dsimp only at h
        refine Or.inr ⟨rfl, ?_⟩
        obtain ⟨cl, hcl, h⟩ := h
        cases cl with
        | absent =>
          simp only [Bool.false_eq_true, ite_false] at h
          cases h
          exact Or.inr ⟨cl_absent_inv hcl, rfl⟩
        | value n =>
          dsimp only at h
          cases h
          obtain ⟨v, hv, hcv, rfl⟩ := cl_value_inv hcl
          exact Or.inl ⟨v, hv, hcv, rfl⟩
        | rejected =>
          dsimp only at h
          cases h
        | invalid =>
          dsimp only at h
          cases h

theorem headOnly_length {n : Nat} (h : headOnly (.length n) = true) : n = 0 := by
  cases n with
  | zero => rfl
  | succ k => simp [headOnly] at h

/-! ## The content pieces -/

theorem concat_cons (p : Bytes) (ps : List Bytes) : concat (p :: ps) = p ++ concat ps := rfl

theorem concat_eq_nil {ps : List Bytes} (hne : ∀ p ∈ ps, p ≠ []) (h : concat ps = []) :
    ps = [] := by
  cases ps with
  | nil => rfl
  | cons p t =>
    rw [concat_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (hne p (by simp))

/-- One piece as a chunk: size line, the octets, CRLF (RFC 9112 7.1). -/
def chunkOf (p : Bytes) : Bytes := renderChunkSize p.length ++ CRLF ++ p ++ CRLF

/-- The octets written for the pieces of a body without Content-Length. -/
def bodyOf (chunked : Bool) (pieces : List Bytes) : Bytes :=
  if chunked then concat (pieces.map chunkOf) else concat pieces

theorem contents_nil (st : EncState) : refEnc.contents st [] = some ([], st) := rfl

theorem refEnc_content : refEnc.content = encContent := rfl

theorem refEnc_finish : refEnc.finish = encFinish := rfl

theorem contents_cons_none {st : EncState} {p : Bytes} (ps : List Bytes)
    (h : encContent st p = none) : refEnc.contents st (p :: ps) = none := by
  rw [Encoder.contents, refEnc_content, h]

theorem contents_cons_some {st st1 : EncState} {p o : Bytes} (ps : List Bytes)
    (h : encContent st p = some (o, st1)) :
    refEnc.contents st (p :: ps) =
      (refEnc.contents st1 ps).map (fun r => (o ++ r.1, r.2)) := by
  rw [Encoder.contents, refEnc_content, h]

theorem allow_of {st : EncState} {p : Bytes}
    (h : ¬ (p.isEmpty || !st.allowContent) = true) : st.allowContent = true := by
  cases ha : st.allowContent with
  | true => rfl
  | false => exact absurd (by simp [ha]) h

theorem go_of {st : EncState} {p : Bytes} (hp : p ≠ []) (ha : st.allowContent = true) :
    ¬ (p.isEmpty || !st.allowContent) = true := by
  simp [ha, hp]

/-- Under Content-Length the pieces are written as they are and may not exceed
the length. -/
theorem contents_length_sound : ∀ (pieces : List Bytes) (st : EncState) (n : Nat) (out : Bytes)
    (st' : EncState), st.remaining = some n → refEnc.contents st pieces = some (out, st') →
      out = concat pieces ∧ (concat pieces).length ≤ n ∧
        st'.remaining = some (n - (concat pieces).length) ∧
        (pieces ≠ [] → st.allowContent = true)
  | [], st, n, out, st', hr, h => by
    rw [contents_nil] at h
    cases h
    exact ⟨rfl, Nat.zero_le _, hr, fun h => absurd rfl h⟩
  | p :: ps, st, n, out, st', hr, h => by
    cases hc : encContent st p with
    | none =>
      rw [contents_cons_none ps hc] at h
      cases h
    | some x =>
      obtain ⟨o1, st1⟩ := x
      rw [contents_cons_some ps hc] at h
      cases hrest : refEnc.contents st1 ps with
      | none =>
        rw [hrest] at h
        cases h
      | some y =>
        obtain ⟨o2, st2⟩ := y
        rw [hrest] at h
        cases h
        unfold encContent at hc
        simp only [hr] at hc
        split at hc
        · cases hc
        · rename_i hgo
          split at hc
          · rename_i hle
            cases hc
            obtain ⟨h1, h2, h3, _⟩ :=
              contents_length_sound ps _ (n - p.length) _ _ rfl hrest
            refine ⟨by rw [concat_cons, h1], ?_, ?_, fun _ => allow_of hgo⟩
            · rw [concat_cons, List.length_append]
              omega
            · rw [h3, concat_cons, List.length_append, Nat.sub_sub]
          · cases hc

theorem contents_length_complete : ∀ (pieces : List Bytes) (st : EncState) (n : Nat),
    st.remaining = some n → (∀ p ∈ pieces, p ≠ []) → (pieces ≠ [] → st.allowContent = true) →
      (concat pieces).length ≤ n →
      ∃ st', refEnc.contents st pieces = some (concat pieces, st') ∧
        st'.remaining = some (n - (concat pieces).length)
  | [], st, n, hr, _, _, _ => ⟨st, rfl, hr⟩
  | p :: ps, st, n, hr, hne, ha, hle => by
    have hA : st.allowContent = true := ha (by simp)
    rw [concat_cons, List.length_append] at hle
    have hc : encContent st p =
        some (p, { st with remaining := some (n - p.length), sawContent := true }) := by
      unfold encContent
      simp only [hr]
      rw [ite_eq_right (go_of (hne p (by simp)) hA), ite_eq_left (by omega)]
    obtain ⟨st2, h2, hr2⟩ := contents_length_complete ps
      { st with remaining := some (n - p.length), sawContent := true } (n - p.length) rfl
      (fun q hq => hne q (by simp [hq])) (fun _ => hA) (by omega)
    refine ⟨st2, ?_, ?_⟩
    · rw [contents_cons_some ps hc, h2]
      rfl
    · rw [hr2, concat_cons, List.length_append, Nat.sub_sub]

/-- Without Content-Length each piece is written as a chunk under a final
chunked coding, and as it is otherwise. -/
theorem contents_open_sound : ∀ (pieces : List Bytes) (st : EncState) (out : Bytes)
    (st' : EncState), st.remaining = none → refEnc.contents st pieces = some (out, st') →
      out = bodyOf st.chunked pieces ∧ st'.remaining = none ∧ st'.chunked = st.chunked ∧
        st'.needContent = st.needContent ∧ st'.trailersOk = st.trailersOk ∧
        (pieces ≠ [] → st.allowContent = true)
  | [], st, out, st', hr, h => by
    rw [contents_nil] at h
    cases h
    refine ⟨?_, hr, rfl, rfl, rfl, fun h => absurd rfl h⟩
    unfold bodyOf
    cases st.chunked <;> rfl
  | p :: ps, st, out, st', hr, h => by
    cases hc : encContent st p with
    | none =>
      rw [contents_cons_none ps hc] at h
      cases h
    | some x =>
      obtain ⟨o1, st1⟩ := x
      rw [contents_cons_some ps hc] at h
      cases hrest : refEnc.contents st1 ps with
      | none =>
        rw [hrest] at h
        cases h
      | some y =>
        obtain ⟨o2, st2⟩ := y
        rw [hrest] at h
        cases h
        unfold encContent at hc
        simp only [hr] at hc
        split at hc
        · cases hc
        · rename_i hgo
          cases hc
          obtain ⟨h1, h2, h3, h4, h5, _⟩ :=
            contents_open_sound ps _ _ _ rfl hrest
          have h1' : o2 = bodyOf st.chunked ps := h1
          refine ⟨?_, h2, h3, h4, h5, fun _ => allow_of hgo⟩
          rw [h1']
          unfold bodyOf chunkOf
          cases st.chunked <;> rfl

theorem contents_open_complete : ∀ (pieces : List Bytes) (st : EncState),
    st.remaining = none → (∀ p ∈ pieces, p ≠ []) → (pieces ≠ [] → st.allowContent = true) →
      ∃ st', refEnc.contents st pieces = some (bodyOf st.chunked pieces, st') ∧
        st'.remaining = none ∧ st'.chunked = st.chunked ∧ st'.needContent = st.needContent ∧
        st'.trailersOk = st.trailersOk
  | [], st, hr, _, _ => by
    refine ⟨st, ?_, hr, rfl, rfl, rfl⟩
    rw [contents_nil]
    unfold bodyOf
    cases st.chunked <;> rfl
  | p :: ps, st, hr, hne, ha => by
    have hA : st.allowContent = true := ha (by simp)
    have hc : encContent st p =
        some (if st.chunked then renderChunkSize p.length ++ CRLF ++ p ++ CRLF else p,
          { st with sawContent := true }) := by
      unfold encContent
      simp only [hr]
      rw [ite_eq_right (go_of (hne p (by simp)) hA)]
    obtain ⟨st2, h2, h3, h4, h5, h6⟩ := contents_open_complete ps { st with sawContent := true }
      hr (fun q hq => hne q (by simp [hq])) (fun _ => hA)
    have h2' : refEnc.contents { st with sawContent := true } ps =
        some (bodyOf st.chunked ps, st2) := h2
    refine ⟨st2, ?_, h3, h4, h5, h6⟩
    rw [contents_cons_some ps hc, h2']
    unfold bodyOf chunkOf
    cases st.chunked <;> rfl

/-! ## The end of the body -/

theorem finish_length {st : EncState} {n : Nat} {tr : List Field} {e : Bytes}
    (hr : st.remaining = some n) :
    encFinish st tr = some e ↔ (n = 0 ∧ tr = [] ∧ e = []) := by
  unfold encFinish
  simp only [hr]
  by_cases hc : (n == 0 && tr.isEmpty) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    constructor
    · intro h
      cases h
      exact ⟨hc.1, hc.2, rfl⟩
    · rintro ⟨_, _, rfl⟩
      rfl
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · rintro ⟨h1, h2, _⟩
      exact absurd (by simp [h1, h2]) hc

theorem finish_chunked {st : EncState} {tr : List Field} (hr : st.remaining = none)
    (hc : st.chunked = true) (hn : st.needContent = false) :
    encFinish st tr =
      if st.trailersOk tr = true then
        some (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf tr) ++ CRLF)
      else none := by
  unfold encFinish
  simp only [hr, hc, hn]
  cases st.trailersOk tr <;> simp

/-! ## A chunked body -/

theorem chunks_each : ∀ pieces : List Bytes, (∀ p ∈ pieces, p ≠ []) →
    Each2 (ChunkStrict (lit [])) (pieces.map chunkOf)
      (pieces.map (fun p => (⟨[], p⟩ : Chunk)))
  | [], _ => .nil
  | p :: ps, h =>
    .cons ⟨renderChunkSize p.length, rfl, renderChunkSize_ok p.length, h p (by simp)⟩
      (chunks_each ps (fun q hq => h q (by simp [hq])))

theorem chunks_content (pieces : List Bytes) :
    concat ((pieces.map (fun p => (⟨[], p⟩ : Chunk))).map (·.data)) = concat pieces := by
  induction pieces with
  | nil => rfl
  | cons p ps ih =>
    show p ++ concat ((ps.map (fun p => (⟨[], p⟩ : Chunk))).map (·.data)) = p ++ concat ps
    rw [ih]

/-- The chunks, last-chunk and trailer section `refEnc` writes are a chunked
body carrying the pieces and the trailer fields (RFC 9112 7.1). -/
theorem chunked_strict {pieces : List Bytes} {tr : List Field} (hne : ∀ p ∈ pieces, p ≠ [])
    (htr : tr.all sendFieldB = true) :
    ∃ cb, ChunkedStrict (concat (pieces.map chunkOf) ++
        (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf tr) ++ CRLF)) cb ∧
      cb.content = concat pieces ∧ cb.trailers = tr :=
  ⟨⟨pieces.map (fun p => ⟨[], p⟩), [], tr⟩,
    ⟨pieces.map chunkOf, renderChunkSize 0, fieldLinesOf tr,
      by simp only [List.append_assoc], chunks_each pieces hne, renderChunkSize_last,
      sendFields_canonical tr htr⟩,
    chunks_content pieces, rfl⟩

/-! ## A whole message -/

theorem message_none (kind : BodyKind) (pieces : List Bytes) (trailers : List Field) :
    refEnc.message kind none pieces trailers = none := by
  simp only [Encoder.message]

theorem message_done {kind : BodyKind} {hb bytes : Bytes} {pieces : List Bytes}
    {trailers : List Field}
    (h : refEnc.message kind (some (hb, none)) pieces trailers = some bytes) :
    pieces = [] ∧ trailers = [] ∧ bytes = hb := by
  cases pieces with
  | nil =>
    cases trailers with
    | nil =>
      simp only [Encoder.message] at h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    | cons _ _ => simp [Encoder.message] at h
  | cons _ _ => simp [Encoder.message] at h

theorem message_done_nil (kind : BodyKind) (hb : Bytes) :
    refEnc.message kind (some (hb, none)) [] [] = some hb := by
  simp only [Encoder.message]

theorem message_some_none {kind : BodyKind} {hb : Bytes} {st : EncState} {pieces : List Bytes}
    {trailers : List Field} (h : refEnc.contents st pieces = none) :
    refEnc.message kind (some (hb, some st)) pieces trailers = none := by
  simp only [Encoder.message, h]

theorem message_some_close {kind : BodyKind} {hb out : Bytes} {st st' : EncState}
    {pieces : List Bytes} (h : refEnc.contents st pieces = some (out, st'))
    (hk : toClose kind = true) :
    refEnc.message kind (some (hb, some st)) pieces [] = some (hb ++ out) := by
  simp only [Encoder.message, h, hk, ite_true]

theorem message_some_close_cons {kind : BodyKind} {hb out : Bytes} {st st' : EncState}
    {pieces : List Bytes} (t : Field) (ts : List Field)
    (h : refEnc.contents st pieces = some (out, st')) (hk : toClose kind = true) :
    refEnc.message kind (some (hb, some st)) pieces (t :: ts) = none := by
  simp only [Encoder.message, h, hk, ite_true]

theorem message_some_finish {kind : BodyKind} {hb out : Bytes} {st st' : EncState}
    {pieces : List Bytes} {trailers : List Field}
    (h : refEnc.contents st pieces = some (out, st')) (hk : toClose kind = false) :
    refEnc.message kind (some (hb, some st)) pieces trailers =
      (encFinish st' trailers).map (fun e => hb ++ out ++ e) := by
  simp only [Encoder.message, h, hk, Bool.false_eq_true, ite_false, refEnc_finish]

/-- What a written message is, by kind: the head alone; the pieces under
Content-Length, of that length in all; one chunk per piece, the last-chunk and
the trailer section; or the pieces up to the close. -/
theorem message_sound {kind : BodyKind} {hb bytes : Bytes} {ac : Bool}
    {tok : List Field → Bool} {pieces : List Bytes} {trailers : List Field}
    (h : refEnc.message kind (some (hb, encStateFor kind ac false tok)) pieces trailers =
      some bytes) :
    (headOnly kind = true ∧ pieces = [] ∧ trailers = [] ∧ bytes = hb) ∨
    (headOnly kind = false ∧ (pieces ≠ [] → ac = true) ∧ ∃ body, bytes = hb ++ body ∧
      ((∃ n, kind = .length n ∧ body = concat pieces ∧ (concat pieces).length = n ∧
          trailers = []) ∨
       (∃ o, kind = .chunked o ∧
          body = concat (pieces.map chunkOf) ++
            (renderChunkSize 0 ++ CRLF ++ joinLines (fieldLinesOf trailers) ++ CRLF) ∧
          tok trailers = true) ∨
       (toClose kind = true ∧ body = concat pieces ∧ trailers = []))) := by
  unfold encStateFor at h
  cases hk : headOnly kind with
  | true =>
    rw [hk] at h
    simp only [ite_true] at h
    exact Or.inl ⟨rfl, message_done h⟩
  | false =>
    rw [hk] at h
    simp only [Bool.false_eq_true, ite_false] at h
    refine Or.inr ⟨rfl, ?_⟩
    cases hcont : refEnc.contents _ pieces with
    | none =>
      rw [message_some_none hcont] at h
      cases h
    | some x =>
      obtain ⟨out, st'⟩ := x
      cases kind with
      | length n =>
        obtain ⟨h1, h2, h3, h4⟩ := contents_length_sound pieces _ n out st' rfl hcont
        rw [message_some_finish hcont rfl] at h
        cases hf : encFinish st' trailers with
        | none =>
          rw [hf] at h
          cases h
        | some e =>
          rw [hf] at h
          cases h
          obtain ⟨hz, htr, rfl⟩ := (finish_length h3).mp hf
          refine ⟨h4, out, List.append_nil _, Or.inl ⟨n, rfl, h1, ?_, htr⟩⟩
          omega
      | chunked o =>
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := contents_open_sound pieces _ out st' rfl hcont
        rw [message_some_finish hcont rfl, finish_chunked h2 h3 h4] at h
        have h5' : st'.trailersOk = tok := h5
        rw [h5'] at h
        cases ht : tok trailers with
        | false =>
          rw [ht] at h
          simp only [Bool.false_eq_true, ite_false] at h
          cases h
        | true =>
          rw [ht] at h
          simp only [ite_true] at h
          cases h
          exact ⟨h6, _, List.append_assoc _ _ _,
            Or.inr (Or.inl ⟨o, rfl, by rw [h1]; rfl, rfl⟩)⟩
      | untilClose o =>
        obtain ⟨h1, _, _, _, _, h6⟩ := contents_open_sound pieces _ out st' rfl hcont
        cases trailers with
        | nil =>
          rw [message_some_close hcont rfl] at h
          cases h
          exact ⟨h6, out, rfl, Or.inr (Or.inr ⟨rfl, h1, rfl⟩)⟩
        | cons t ts =>
          rw [message_some_close_cons t ts hcont rfl] at h
          cases h
      | untilCloseOpaque =>
        obtain ⟨h1, _, _, _, _, h6⟩ := contents_open_sound pieces _ out st' rfl hcont
        cases trailers with
        | nil =>
          rw [message_some_close hcont rfl] at h
          cases h
          exact ⟨h6, out, rfl, Or.inr (Or.inr ⟨rfl, h1, rfl⟩)⟩
        | cons t ts =>
          rw [message_some_close_cons t ts hcont rfl] at h
          cases h
      | none => cases hk
      | tunnel => cases hk
      | switched => cases hk

/-- No message that fits its kind is refused after the head. -/
theorem message_complete (kind : BodyKind) (hb : Bytes) (ac : Bool) (tok : List Field → Bool)
    (pieces : List Bytes) (trailers : List Field) (hne : ∀ p ∈ pieces, p ≠ [])
    (hho : headOnly kind = true → pieces = [] ∧ trailers = [])
    (hac : pieces ≠ [] → ac = true)
    (hlen : ∀ n, kind = .length n → (concat pieces).length = n)
    (hnotr : (∀ o, kind ≠ .chunked o) → trailers = [])
    (htok : tok trailers = true) :
    refEnc.message kind (some (hb, encStateFor kind ac false tok)) pieces trailers ≠ none := by
  unfold encStateFor
  cases hk : headOnly kind with
  | true =>
    obtain ⟨rfl, rfl⟩ := hho hk
    simp only [ite_true]
    rw [message_done_nil]
    intro h
    cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases kind with
    | length n =>
      obtain ⟨st', hc, hr⟩ := contents_length_complete pieces
        { remaining := some n, chunked := false, allowContent := ac, needContent := false,
          sawContent := false, trailersOk := tok } n rfl hne hac
        (Nat.le_of_eq (hlen n rfl))
      have htr : trailers = [] := hnotr (fun o h => by cases h)
      have hf : encFinish st' trailers = some [] :=
        (finish_length hr).mpr ⟨by rw [hlen n rfl]; omega, htr, rfl⟩
      rw [message_some_finish hc rfl, hf]
      intro h
      cases h
    | chunked o =>
      obtain ⟨st', hc, h2, h3, h4, h5⟩ := contents_open_complete pieces
        { remaining := none, chunked := true, allowContent := ac, needContent := false,
          sawContent := false, trailersOk := tok } rfl hne hac
      have h5' : st'.trailersOk = tok := h5
      rw [message_some_finish hc rfl, finish_chunked h2 h3 h4, h5', htok]
      simp only [ite_true]
      intro h
      cases h
    | untilClose o =>
      obtain ⟨st', hc, _⟩ := contents_open_complete pieces
        { remaining := none, chunked := false, allowContent := ac, needContent := false,
          sawContent := false, trailersOk := tok } rfl hne hac
      have htr : trailers = [] := hnotr (fun o h => by cases h)
      subst htr
      rw [message_some_close hc rfl]
      intro h
      cases h
    | untilCloseOpaque =>
      obtain ⟨st', hc, _⟩ := contents_open_complete pieces
        { remaining := none, chunked := false, allowContent := ac, needContent := false,
          sawContent := false, trailersOk := tok } rfl hne hac
      have htr : trailers = [] := hnotr (fun o h => by cases h)
      subst htr
      rw [message_some_close hc rfl]
      intro h
      cases h
    | none => cases hk
    | tunnel => cases hk
    | switched => cases hk

end EncResp

end Http1Spec.Ref
