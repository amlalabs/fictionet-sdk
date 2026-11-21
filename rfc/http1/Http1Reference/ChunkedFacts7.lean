import Http1Reference.ChunkedFacts6

/-!
# What each answer of `chunkedRun` means (RFC 9112 7.1, 7.1.2)

The proofs of the theorems stated in `Chunked.lean`.
-/

namespace Http1Spec.Ref.ChunkedFacts

set_option autoImplicit false

section
variable {ch : Choices} (h : StrictLines ch)
include h

theorem recvChunked_unique {f f' : Bool} {s rest rest' : Bytes} {cb cb' : ChunkedBody}
    {tlen tlen' : Nat} (h1 : RecvChunked ch f s cb rest tlen)
    (h2 : RecvChunked ch f' s cb' rest' tlen') :
    cb.content = cb'.content ∧ rest = rest' ∧ tlen = tlen' := by
  obtain ⟨sect, tl, hf, hl, _, hlen⟩ := recv_framed h h1
  obtain ⟨sect', tl', hf', hl', _, hlen'⟩ := recv_framed h h2
  obtain ⟨hd, ht⟩ := framed_unique h hf hf'
  obtain ⟨hs, _, hr⟩ := complete_unique h hl hl' ht
  exact ⟨hd, hr, by rw [← hlen, ← hlen', hs]⟩

end

end Http1Spec.Ref.ChunkedFacts
