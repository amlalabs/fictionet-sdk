import Http1Reference.ChunkLine
import Http1Reference.FieldSection

/-!
# Reading a chunked body (RFC 9112 7.1, 7.1.1, 7.1.2)

`chunkedRun` reads the octets after the head of a message whose final coding is
chunked: chunk after chunk, then the trailer section. Its answer is for exactly
the octets given: the body ended, or it can still end and this content is
already in, or no further octets can make it a chunked body.

A malformed chunk is reported as soon as the octets rule out every completion,
not at the end of a line: a body that cannot end may not be waited on
(`bodyPending` in the spec).
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- A server's limits on a request body (RFC 9110 5.4, 15.5.14). A client has
none. -/
structure BodyLimits where
  maxContent : Nat
  maxTrailer : Nat
  maxFieldLine : Nat
deriving DecidableEq, Repr

/-- What the octets of a chunked body amount to. -/
inductive ChunkRun where
  /-- The body ended: its content, its trailer fields, and what follows it. -/
  | done (content : Bytes) (trailers : List Field) (rest : Bytes)
  /-- The body has not ended and still can: the content already in. -/
  | more (content : Bytes)
  /-- The body cannot be read to its end: the content read before that, and why. -/
  | broken (content : Bytes) (e : RequestError)
deriving DecidableEq, Repr

/-- The chunk-size line at a chunk boundary. -/
inductive SizeLine where
  /-- A line with no CR and no LF, ended by CRLF, and what follows. -/
  | line (l rest : Bytes)
  /-- No line end yet: the octets so far (no CR, no LF), and whether a CR has
  come that an LF may still follow. -/
  | unfinished (p : Bytes) (crPending : Bool)
  /-- An LF with no CR before it, or a CR with no LF after it. -/
  | bad
deriving DecidableEq, Repr

/-- Read to the first CR or LF. -/
def readSizeLine (s : Bytes) : SizeLine :=
  let l := s.takeWhile (fun x => x != bCR && x != bLF)
  match s.dropWhile (fun x => x != bCR && x != bLF) with
  | [] => .unfinished l false
  | x :: r =>
    if x == bCR then
      match r with
      | [] => .unfinished l true
      | y :: r' => if y == bLF then .line l r' else .bad
    else .bad

/-! ## The trailer section -/

/-- An octet a field value may hold. -/
def isValueOctet (x : Byte) : Bool := isFieldVchar x || isWsp x

/-- The first physical line of a field: a name, a colon, then value octets.
Whatever continuation lines follow, the logical line is then a field line. -/
def fieldHeadOk (l : Bytes) : Bool :=
  !(l.takeWhile isTchar).isEmpty &&
    match l.dropWhile isTchar with
    | x :: r => x == bColon && r.all isValueOctet
    | [] => false

/-- The start of such a line. -/
def fieldHeadPrefixOk (p : Bytes) : Bool :=
  match p.dropWhile isTchar with
  | [] => true
  | x :: r => !(p.takeWhile isTchar).isEmpty && x == bColon && r.all isValueOctet

/-- A continuation line (it starts with whitespace): value octets only. -/
def contOk (l : Bytes) : Bool := l.all isValueOctet

/-- One finished trailer line can be part of a field section whose obs-folds are
replaced. `prev`: a field line came before it. -/
def trailerLineOk (prev : Bool) (l : Bytes) : Bool :=
  if startsWs l then prev && contOk l else fieldHeadOk l

/-- The finished lines so far can be part of such a section. -/
def trailerLinesOk : Bool → List Bytes → Bool
  | _, [] => true
  | prev, l :: ls => trailerLineOk prev l && trailerLinesOk true ls

/-- The unfinished line can still become a line of such a section, or the empty
line that ends it. A CR at its end is the start of its CRLF. -/
def trailerTailOk (prev : Bool) (p : Bytes) : Bool :=
  if p.getLast? == some bCR then
    p.dropLast.isEmpty || trailerLineOk prev p.dropLast
  else if startsWs p then prev && contOk p
  else fieldHeadPrefixOk p

/-- The trailer octets counted against the server's limit (`ChunkedTrailerPart`
in the spec): the section without its final empty line; while unfinished, all
octets so far, except a lone CR at a line boundary, which may be the start of
the final CRLF. -/
def trailerPart (t : Bytes) : HeadScan → Bytes
  | .complete _ _ rest => t.take (t.length - 2 - rest.length)
  | .inFields _ _ tail => if tail == [bCR] then t.dropLast else t
  | _ => t

/-- The trailer section, read from the octets after the last-chunk line. `c` is
the content of the chunks before it. With limits (a server) an obs-fold is
rejected and the section is bounded; without (a client) each obs-fold is
replaced by one SP. -/
def trailerRun (lim : Option BodyLimits) (c t : Bytes) : ChunkRun :=
  let sc := scanFieldLines [] (t.length + 1) [] t
  let part := trailerPart t sc
  let tooLarge :=
    match lim with
    | some b => decide (part.length > b.maxTrailer) || fieldLineTooLongB b.maxFieldLine part
    | none => false
  match sc with
  | .complete _ lines rest =>
    match lim with
    | some _ =>
      if hasFoldB lines then .broken c .obsFold
      else if tooLarge then .broken c .trailerTooLarge
      else
        match parseFieldsStrict lines with
        | some ts => .done c ts rest
        | none => .broken c .badChunked
    | none =>
      match parseFieldsFold lines with
      | some ts => .done c ts rest
      | none => .broken c .badChunked
  | .inFields _ lines tail =>
    if tooLarge then .broken c .trailerTooLarge
    else if trailerLinesOk false lines && trailerTailOk (!lines.isEmpty) tail then .more c
    else .broken c .badChunked
  | _ => if tooLarge then .broken c .trailerTooLarge else .broken c .badChunked

/-! ## Chunks -/

/-- Chunks from a chunk boundary. `c` is the content of the chunks before it.
The fuel is one more than the octets left; each chunk consumes its CRLFs. -/
def chunksGo (lim : Option BodyLimits) : Nat → Bytes → Bytes → ChunkRun
  | 0, c, _ => .more c
  | fuel + 1, c, s =>
    match readSizeLine s with
    | .bad => .broken c .badChunked
    | .unfinished p cr =>
      if (if cr then (parseChunkLine p).isSome else chunkLinePrefixB p) then .more c
      else .broken c .badChunked
    | .line l rest =>
      match parseChunkLine l with
      | none => .broken c .badChunked
      | some (size, _) =>
        if size == 0 then trailerRun lim c rest
        else if (match lim with
            | some b => decide (c.length + size > b.maxContent)
            | none => false) then .broken c .contentTooLarge
        else
          let c' := c ++ rest.take size
          match rest.drop size with
          | [] => .more c'
          | [x] => if x == bCR then .more c' else .broken c' .badChunked
          | x :: y :: rest' =>
            if x == bCR && y == bLF then chunksGo lim fuel c' rest' else .broken c' .badChunked

/-- The chunked body at the front of `s`. -/
def chunkedRun (lim : Option BodyLimits) (s : Bytes) : ChunkRun :=
  chunksGo lim (s.length + 1) [] s

/-! ## What each answer means in the spec's terms -/

/-- The trailer section of the chunked body at the front of `s` is complete and
holds an obs-fold (`hasTrailerObsFold` in the spec, for the body alone). -/
def TrailerFold (ch : Choices) (s : Bytes) : Prop :=
  ∃ tlines norms, ChunkedTrailerLines ch s tlines ∧ Each2 (NormCR ch) tlines norms ∧
    ∃ pre a c post, norms = pre ++ a :: c :: post ∧ startsWs a = false ∧ startsWs c = true

/-- The trailer section of the chunked body at the front of `s` is over the
server's limits (the body part of `RequestError.trailerTooLarge`). -/
def TrailerTooLarge (b : BodyLimits) (ch : Choices) (s : Bytes) : Prop :=
  (∃ part, ChunkedTrailerPart ch s part ∧
    (part.length > b.maxTrailer ∨ FieldLineTooLong ch b.maxFieldLine part)) ∨
  (∃ tlines, ChunkedTrailerLines ch s tlines ∧
    (∃ kept logical ts, RecvFieldSectionL ch false ch.foldAllowed tlines kept logical ts) ∧
    ∀ kept logical ts, RecvFieldSectionL ch false ch.foldAllowed tlines kept logical ts →
      ¬ FieldLinesWithin b.maxFieldLine kept logical)

/-- Every way the chunked body starting with `s` can still end carries more
content than `max` (the body part of `RequestError.contentTooLarge`). -/
def ContentOver (ch : Choices) (fold : Bool) (max : Nat) (s : Bytes) : Prop :=
  (∃ ext cb rest tlen, RecvChunked ch fold (s ++ ext) cb rest tlen) ∧
  ∀ ext cb rest tlen, RecvChunked ch fold (s ++ ext) cb rest tlen → cb.content.length > max

/-- A chunked body is read one way: its content, what follows it and the size
of its trailer section are fixed by the octets (the trailer values can differ
in the SP that replace an obs-fold). -/
theorem recvChunked_unique (ch : Choices) (h : StrictLines ch) {f f' : Bool} {s rest rest' : Bytes}
    {cb cb' : ChunkedBody} {tlen tlen' : Nat} (h1 : RecvChunked ch f s cb rest tlen)
    (h2 : RecvChunked ch f' s cb' rest' tlen') :
    cb.content = cb'.content ∧ rest = rest' ∧ tlen = tlen' := by
  sorry

/-- The body ended, for a client. -/
theorem chunkedRun_done_client (ch : Choices) (h : StrictLines ch) (s c rest : Bytes)
    (ts : List Field) (hr : chunkedRun none s = .done c ts rest) :
    ∃ cb tlen, RecvChunked ch true s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts := by
  sorry

/-- The body ended, for a server: it is a chunked body with no obs-fold, within
the limits, and none of the body errors applies. -/
theorem chunkedRun_done_server (ch : Choices) (h : StrictLines ch) (b : BodyLimits)
    (s c rest : Bytes) (ts : List Field) (hr : chunkedRun (some b) s = .done c ts rest) :
    (∃ cb tlen tlines, RecvChunked ch false s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts ∧
      tlen ≤ b.maxTrailer ∧ ChunkedTrailerLines ch s tlines ∧
      parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ b.maxFieldLine) ∧
    ¬ ChunkedBroken ch false s ∧ ¬ TrailerFold ch s ∧ (ch.obsFold = .reject → ¬ TrailerTooLarge b ch s) := by
  sorry

/-- The body has not ended and still can; the content reported is in the octets. -/
theorem chunkedRun_more (ch : Choices) (h : StrictLines ch) (lim : Option BodyLimits)
    (s c : Bytes) (hr : chunkedRun lim s = .more c) :
    (¬ ∃ cb rest tlen, RecvChunked ch true s cb rest tlen) ∧
    (∃ ext cb rest tlen, RecvChunked ch true (s ++ ext) cb rest tlen) ∧
    Interface.ChunkContentPrefix ch s c := by
  sorry

/-- A client's broken body: no further octets make it a chunked body. -/
theorem chunkedRun_broken_client (ch : Choices) (h : StrictLines ch) (s c : Bytes)
    (e : RequestError) (hr : chunkedRun none s = .broken c e) :
    e = .badChunked ∧ ChunkedBroken ch true s ∧ Interface.ChunkContentPrefix ch s c := by
  sorry

/-- A server's broken body: which errors it reports, and for each what holds of
the octets it had read when it stopped (`seen`; all of `s`, except that content
over the limit is known at the chunk-size line, whatever follows it). An error
with a required status is never passed over for one without
(`ErrorHasRequiredStatus`, `ErrorExactStatus` in the spec). -/
theorem chunkedRun_broken_server (ch : Choices) (h : StrictLines ch) (hfold : ch.obsFold = .reject)
    (b : BodyLimits) (s c : Bytes) (e : RequestError)
    (hr : chunkedRun (some b) s = .broken c e) :
    ∃ seen, seen <+: s ∧ chunkedRun (some b) seen = .broken c e ∧
    Interface.ChunkContentPrefix ch seen c ∧
    ((e = .obsFold ∧ TrailerFold ch seen) ∨
     (e = .trailerTooLarge ∧ TrailerTooLarge b ch seen ∧ ¬ TrailerFold ch seen) ∨
     (e = .badChunked ∧ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧
       ¬ TrailerTooLarge b ch seen) ∨
     (e = .contentTooLarge ∧ ContentOver ch false b.maxContent seen ∧
       ¬ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧ ¬ TrailerTooLarge b ch seen)) := by
  sorry

/-- A client's broken body stays broken, with the same content, when more octets
follow. -/
theorem chunkedRun_broken_append (s c more : Bytes) (e : RequestError)
    (hr : chunkedRun none s = .broken c e) : chunkedRun none (s ++ more) = .broken c e := by
  sorry

/-- A body that ended stays ended, with the same content and trailers, when more
octets follow. -/
theorem chunkedRun_done_append (lim : Option BodyLimits) (s c rest more : Bytes)
    (ts : List Field) (hr : chunkedRun lim s = .done c ts rest) :
    chunkedRun lim (s ++ more) = .done c ts (rest ++ more) := by
  sorry

/-- The content of a run. -/
def ChunkRun.content : ChunkRun → Bytes
  | .done c _ _ => c
  | .more c => c
  | .broken c _ => c

/-- Reading more octets of an unfinished body only adds content. -/
theorem chunkedRun_more_append (lim : Option BodyLimits) (s c more : Bytes)
    (hr : chunkedRun lim s = .more c) : c <+: (chunkedRun lim (s ++ more)).content := by
  sorry

end Http1Spec.Ref
