import Http1Reference.ChunkedFacts7

/-!
# Reading a chunked body (RFC 9112 7.1, 7.1.1, 7.1.2)

`chunkedRun` reads the octets after the head of a message whose final coding is
chunked: chunk after chunk, then the trailer section. Its answer is for exactly
the octets given: the body ended, or it can still end and this content is
already in, or the recipient stops reading it.

A malformed chunk is reported as soon as the octets rule out every completion,
not at the end of a line: a body that cannot end may not be waited on
(`bodyPending` in the spec). Both recipients bound the content and the trailer
section. A server reports a body over its limits before a malformed one; a
client gives up on a body over its limits only when the body is not malformed.

The reader (`chunkedRun`, `trailerRun`, `chunksGo`, `BodyLimits`, `ChunkRun`)
and the conditions `TrailerFold`, `TrailerTooLarge` and `ContentOver` are
defined in `ChunkedFacts.lean`. This file states what each answer means in the
spec's terms; the proofs are in `ChunkedFacts2.lean` to `ChunkedFacts7.lean`.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- A chunked body is read one way: its content, what follows it and the size
of its trailer section are fixed by the octets (the trailer values can differ
in the SP that replace an obs-fold). -/
theorem recvChunked_unique (ch : Choices) (h : StrictLines ch) {f f' : Bool} {s rest rest' : Bytes}
    {cb cb' : ChunkedBody} {tlen tlen' : Nat} (h1 : RecvChunked ch f s cb rest tlen)
    (h2 : RecvChunked ch f' s cb' rest' tlen') :
    cb.content = cb'.content ∧ rest = rest' ∧ tlen = tlen' :=
  ChunkedFacts.recvChunked_unique h h1 h2

/-- The body ended, for a client. -/
theorem chunkedRun_done_client (ch : Choices) (h : StrictLines ch) (b : BodyLimits)
    (s c rest : Bytes) (ts : List Field) (hr : chunkedRun false b s = .done c ts rest) :
    ∃ cb tlen, RecvChunked ch true s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts :=
  ChunkedFacts.chunkedRun_done_client h b s c rest ts hr

/-- The body ended, for a server: it is a chunked body with no obs-fold, within
the limits, and none of the body errors applies. -/
theorem chunkedRun_done_server (ch : Choices) (h : StrictLines ch) (b : BodyLimits)
    (s c rest : Bytes) (ts : List Field) (hr : chunkedRun true b s = .done c ts rest) :
    (∃ cb tlen tlines, RecvChunked ch false s cb rest tlen ∧ cb.content = c ∧ cb.trailers = ts ∧
      tlen ≤ b.maxTrailer ∧ ChunkedTrailerLines ch s tlines ∧
      parseFieldsStrict tlines = some ts ∧ ∀ l ∈ tlines, l.length ≤ b.maxFieldLine) ∧
    ¬ ChunkedBroken ch false s ∧ ¬ TrailerFold ch s ∧ (ch.obsFold = .reject → ¬ TrailerTooLarge b ch s) :=
  ChunkedFacts.chunkedRun_done_server h b s c rest ts hr

/-- The body has not ended and still can; the content reported is in the octets. -/
theorem chunkedRun_more (ch : Choices) (h : StrictLines ch) (server : Bool) (b : BodyLimits)
    (s c : Bytes) (hr : chunkedRun server b s = .more c) :
    (¬ ∃ cb rest tlen, RecvChunked ch true s cb rest tlen) ∧
    (∃ ext cb rest tlen, RecvChunked ch true (s ++ ext) cb rest tlen) ∧
    Interface.ChunkContentPrefix ch s c :=
  ChunkedFacts.chunkedRun_more h server b s c hr

/-- A client stops reading a body: the body is malformed (no further octets make
it a chunked body), or it is not malformed and is over the client's limits.
Content over the limit is known at the chunk-size line, whatever follows that
line, so that case is stated for the octets read (`seen`): all of `s` up to the
end of that line. -/
theorem chunkedRun_broken_client (ch : Choices) (h : StrictLines ch) (b : BodyLimits)
    (s c : Bytes) (e : RequestError) (hr : chunkedRun false b s = .broken c e) :
    Interface.ChunkContentPrefix ch s c ∧
    ((e = .badChunked ∧ ChunkedBroken ch true s) ∨
     (e = .trailerTooLarge ∧ ¬ ChunkedBroken ch true s) ∨
     (e = .contentTooLarge ∧ ∃ seen, seen <+: s ∧
       chunkedRun false b seen = .broken c .contentTooLarge ∧ ¬ ChunkedBroken ch true seen)) :=
  ChunkedFacts.chunkedRun_broken_client h b s c e hr

/-- A server's broken body: which errors it reports, and for each what holds of
the octets it had read when it stopped (`seen`; all of `s`, except that content
over the limit is known at the chunk-size line, whatever follows it). An error
with a required status is never passed over for one without
(`ErrorHasRequiredStatus`, `ErrorExactStatus` in the spec). -/
theorem chunkedRun_broken_server (ch : Choices) (h : StrictLines ch) (hfold : ch.obsFold = .reject)
    (b : BodyLimits) (s c : Bytes) (e : RequestError)
    (hr : chunkedRun true b s = .broken c e) :
    ∃ seen, seen <+: s ∧ chunkedRun true b seen = .broken c e ∧
    Interface.ChunkContentPrefix ch seen c ∧
    ((e = .obsFold ∧ TrailerFold ch seen) ∨
     (e = .trailerTooLarge ∧ TrailerTooLarge b ch seen ∧ ¬ TrailerFold ch seen) ∨
     (e = .badChunked ∧ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧
       ¬ TrailerTooLarge b ch seen) ∨
     (e = .contentTooLarge ∧ ContentOver ch false b.maxContent seen ∧
       ¬ ChunkedBroken ch false seen ∧ ¬ TrailerFold ch seen ∧ ¬ TrailerTooLarge b ch seen)) :=
  ChunkedFacts.chunkedRun_broken_server h hfold b s c e hr

/-- A client's malformed body stays malformed, with the same content, when more
octets follow. -/
theorem chunkedRun_broken_append (b : BodyLimits) (s c more : Bytes)
    (hr : chunkedRun false b s = .broken c .badChunked) :
    chunkedRun false b (s ++ more) = .broken c .badChunked :=
  ChunkedFacts.chunkedRun_broken_append b s c more hr

/-- A body that ended stays ended, with the same content and trailers, when more
octets follow. -/
theorem chunkedRun_done_append (server : Bool) (b : BodyLimits) (s c rest more : Bytes)
    (ts : List Field) (hr : chunkedRun server b s = .done c ts rest) :
    chunkedRun server b (s ++ more) = .done c ts (rest ++ more) :=
  ChunkedFacts.chunkedRun_done_append server b s c rest more ts hr

/-- Reading more octets of an unfinished body only adds content. -/
theorem chunkedRun_more_append (server : Bool) (b : BodyLimits) (s c more : Bytes)
    (hr : chunkedRun server b s = .more c) : c <+: (chunkedRun server b (s ++ more)).content :=
  ChunkedFacts.chunkedRun_more_append server b s c more hr

end Http1Spec.Ref
