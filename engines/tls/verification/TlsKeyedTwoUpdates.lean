import TlsKeyedCrypto

/-! # Review 2307 item 13: two KeyUpdates cancel under `keyedCrypto`

`keyedCrypto.expand` XORs the secret with the encoded HkdfLabel. A KeyUpdate
derives the next application traffic secret with label "traffic upd", the
empty context and the hash length (RFC 8446 section 7.2), so the label bytes
are the same for every update of one hash. Two updates XOR the same pad
twice: generation 2 is generation 0, byte for byte. A three-generation write
witness over this crypto cannot tell generation 2 from generation 0, so R1
needs a crypto whose expand is not an involution. -/

namespace TlsEngine

namespace HandshakeExample

/-- XOR with the same pad twice gives back the secret, at its own length. -/
theorem xorPad_twice (s pad : Bytes) : xorPad (xorPad s pad s.length) pad s.length = s := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [xorPad, h2, UInt8.xor_assoc]

/-- Under `keyedCrypto`, two KeyUpdates of a secret of the hash length give
the secret back. -/
theorem keyed_update_twice (w : Codec) (h : Tls.HashAlg) (s : Bytes) (len : s.length = h.length) :
    expandLabel w keyedCrypto h (expandLabel w keyedCrypto h s (text "traffic upd") [] h.length)
      (text "traffic upd") [] h.length = s := by
  simp only [expandLabel, keyedCrypto]
  rw [← len]
  exact xorPad_twice s _

#print axioms keyed_update_twice

end HandshakeExample

end TlsEngine
