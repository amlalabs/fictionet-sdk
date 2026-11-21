import Http1Reference.ChunkedFacts7

/-!
# One reading of a chunked body (RFC 9112 7.1)

Under strict line handling a chunked body has one reading: its content, what
follows it and the size of its trailer section are fixed by the octets
(`recvChunked_unique`). The proofs are in `ChunkedFacts2.lean` to
`ChunkedFacts7.lean`.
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

end Http1Spec.Ref
