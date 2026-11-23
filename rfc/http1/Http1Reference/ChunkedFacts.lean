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

/-- A recipient's limits on a chunked body (RFC 9110 5.4, 15.5.14; RFC 9110 8.6
for a client, which gives up on a body it will not hold). -/
structure BodyLimits where
  /-- The most content the recipient takes: a server's limit (RFC 9110
  15.5.14); for a client, the most it can count (RFC 9112 7.1). -/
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
the content of the chunks before it. Both recipients bound the section. A server
rejects an obs-fold, and reports a section over its limits before one that does
not decode: an error with a required status comes first. A client replaces each
obs-fold by one SP, and gives up on a section over its limits only when the
section is not malformed: a malformed body is reported as such. -/
def trailerRun (server : Bool) (b : BodyLimits) (c t : Bytes) : ChunkRun :=
  let sc := scanFieldLines [] (t.length + 1) [] t
  let part := trailerPart t sc
  let tooLarge := decide (part.length > b.maxTrailer) || fieldLineTooLongB b.maxFieldLine part
  match sc with
  | .complete _ lines rest =>
    if server then
      if hasFoldB lines then .broken c .obsFold
      else if tooLarge then .broken c .trailerTooLarge
      else
        match parseFieldsStrict lines with
        | some ts => .done c ts rest
        | none => .broken c .badChunked
    else
      match parseFieldsFold lines with
      | some ts => if tooLarge then .broken c .trailerTooLarge else .done c ts rest
      | none => .broken c .badChunked
  | .inFields _ lines tail =>
    let ok := trailerLinesOk false lines && trailerTailOk (!lines.isEmpty) tail
    if server then
      if tooLarge then .broken c .trailerTooLarge
      else if ok then .more c
      else .broken c .badChunked
    else
      if !ok then .broken c .badChunked
      else if tooLarge then .broken c .trailerTooLarge
      else .more c
  | _ => if server && tooLarge then .broken c .trailerTooLarge else .broken c .badChunked

/-! ## Chunks -/

/-- Chunks from a chunk boundary. `c` is the content of the chunks before it.
The fuel is one more than the octets left; each chunk consumes its CRLFs. Both
recipients bound the content; content over the limit is known at the chunk-size
line, before the chunk's data. A server's limit is the content it takes (RFC
9110 15.5.14). A client's is the most it can count: RFC 9112 7.1 says "very
large chunk sizes may cause overflows or loss of precision if their values are
not represented accurately in a receiving implementation. Therefore,
recipients MUST anticipate potentially large hexadecimal numerals and prevent
parsing errors due to integer conversion overflows or precision loss due to
integer representation", and RFC 9112 9.5 "A client, server, or proxy MAY
close the transport connection at any time": a client gives up on a chunk it
cannot count, and never misreads it. -/
def chunksGo (server : Bool) (b : BodyLimits) : Nat → Bytes → Bytes → ChunkRun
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
        if size == 0 then trailerRun server b c rest
        else if decide (c.length + size > b.maxContent) then .broken c .contentTooLarge
        else
          let c' := c ++ rest.take size
          match rest.drop size with
          | [] => .more c'
          | [x] => if x == bCR then .more c' else .broken c' .badChunked
          | x :: y :: rest' =>
            if x == bCR && y == bLF then chunksGo server b fuel c' rest'
            else .broken c' .badChunked

/-- The chunked body at the front of `s`, for a server (`server = true`) or a
client, with the recipient's limits. -/
def chunkedRun (server : Bool) (b : BodyLimits) (s : Bytes) : ChunkRun :=
  chunksGo server b (s.length + 1) [] s

/-- A client that can count five octets of content reads a chunk of five
(RFC 9112 7.1): `5 CRLF hello CRLF 0 CRLF CRLF`. -/
theorem chunkedRun_client_counts :
    chunkedRun false ⟨5, 0, 0⟩ (str "5\r\nhello\r\n0\r\n\r\n") = .done (str "hello") [] [] := by
  decide

/-- A client that can count only four octets of content gives up on a chunk of
five at its chunk-size line, rather than misread it (RFC 9112 7.1, 9.5). -/
theorem chunkedRun_client_cannot_count :
    chunkedRun false ⟨4, 0, 0⟩ (str "5\r\nhello\r\n0\r\n\r\n") = .broken [] .contentTooLarge := by
  decide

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

/-- The content of a run. -/
def ChunkRun.content : ChunkRun → Bytes
  | .done c _ _ => c
  | .more c => c
  | .broken c _ => c

end Http1Spec.Ref
