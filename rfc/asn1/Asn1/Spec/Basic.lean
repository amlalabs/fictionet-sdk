import Asn1.Spec.Header

section

set_option autoImplicit false

/-!
# Encoding trees, tags and primitive contents

Facts about `Node`, `HasTag`, `Enc` and the primitive contents rules of
`Asn1ProtoSpec` that the totality and uniqueness proofs share.
-/

namespace Asn1Spec

/-! ## Nodes -/

/-- Whether a node is a constructed encoding (X.690 8.1.2.5). -/
def Node.isCons : Node → Bool
  | .prim _ _ => false
  | .cons _ _ => true

/-- The contents octets of a node (X.690 8.1.1.1 c)). -/
def Node.contents : Node → Bytes
  | .prim _ c => c
  | .cons _ cs => Node.encodeAll cs

theorem Node.encode_eq (n : Node) :
    n.encode = identifierOctets n.tag n.isCons ++ lengthOctets n.contents.length ++ n.contents := by
  cases n <;> simp [Node.encode, Node.tag, Node.isCons, Node.contents]

/-- A node whose header and contents are what `readTlv` read is the TLV read. -/
theorem node_of_header {b : Bytes} {h : Header} {c r : Bytes} (hr : readTlv b = .ok (h, c, r))
    (n : Node) (ht : n.tag = h.tag) (hf : n.isCons = h.constructed) (hc : n.contents = c) :
    b = n.encode ++ r := by
  obtain ⟨h1, h2, _⟩ := readTlv_sound b h c r hr
  rw [h1, Node.encode_eq, ht, hf, hc, h2]

/-- `SplitTlvs` cuts the octets into the TLVs it reads. -/
theorem SplitTlvs.facts {b : Bytes} {ts : List Bytes} (h : SplitTlvs b ts) :
    b = ts.flatten ∧ ∀ t, t ∈ ts → ∃ hd c, readTlv t = .ok (hd, c, []) := by
  induction h with
  | nil => simp
  | @cons b t r hd c ts hr hb _ ih =>
    obtain ⟨h1, h2, h3⟩ := readTlv_sound b hd c r hr
    have ht : t = identifierOctets hd.tag hd.constructed ++ lengthOctets hd.length ++ c := by
      have := hb.symm.trans h1
      exact List.append_cancel_right this
    refine ⟨by rw [hb, ih.1]; simp, ?_⟩
    intro t' ht'
    simp only [List.mem_cons] at ht'
    rcases ht' with rfl | ht'
    · refine ⟨hd, c, ?_⟩
      have := readTlv_build hd.tag hd.constructed c [] (by rw [h2]; exact h3)
      rw [ht, h2, List.append_nil] at *
      simpa [← h2] using this
    · exact ih.2 t' ht'

end Asn1Spec

end
