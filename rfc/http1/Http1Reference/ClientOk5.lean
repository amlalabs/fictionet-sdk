import Http1Reference.Client
import Http1Reference.ClientOk4

/-!
# Reading a body by its kind (RFC 9112 6.3)

What `ReadBody` gives for each kind of body: Content-Length, chunked, and a
body that runs to the close.
-/

namespace Http1Spec.Ref


set_option autoImplicit false

namespace ClientFacts

section Forms

variable {method : Bytes} {rf : List Field} {input : Bytes} {conn : ConnEnd}

end Forms

/-! ## Events and bodies -/

theorem readBody_length_inv {ch : Choices} {f : Bool} {conn : ConnEnd} {n : Nat} {s c : Bytes}
    {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn (.length n) s c t next tlen) : n ≤ s.length := by
  cases h with
  | length hb => simp [← hb]

theorem readBody_chunked_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {o : List TransferCoding} {s c : Bytes} {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn (.chunked o) s c t next tlen) :
    ∃ cb rest tlen', RecvChunked ch f s cb rest tlen' := by
  cases h with
  | chunked hc => exact ⟨_, _, _, hc⟩

theorem readBody_untilClose_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {tcs : List TransferCoding} {s c : Bytes} {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn (.untilClose tcs) s c t next tlen) : conn = .closed := by
  cases h with
  | untilClose hc => exact hc

theorem readBody_opaque_inv {ch : Choices} {f : Bool} {conn : ConnEnd}
    {s c : Bytes} {t : List Field} {next : Option Bytes} {tlen : Nat}
    (h : ReadBody ch f conn .untilCloseOpaque s c t next tlen) : conn = .closed := by
  cases h with
  | untilCloseOpaque hc => exact hc

/-- The trailer fields of a chunked body a strict recipient reads are safe. -/
theorem recvChunked_safe (ch : Choices) (h : StrictLines ch) (defs : FieldDefs) {f : Bool}
    {s rest : Bytes} {cb : ChunkedBody} {tlen : Nat} (hr : RecvChunked ch f s cb rest tlen) :
    FieldsSafe defs cb.trailers := by
  obtain ⟨parts, lastRaw, lastLine, tsect, tlines, endT, -, -, -, -, -, -, -, hfs, -⟩ := hr
  obtain ⟨-, logical, -, hpl⟩ := (recvFieldSection_lines ch h false f tlines cb.trailers).mp hfs
  exact parseFieldLines_safe defs logical cb.trailers hpl

/-! ## The body of a head the function decodes -/

section Decoded

variable {method p start : Bytes} {fls : List Bytes} {ah : Bytes}
  {sl : StatusLine} {fs : List Field} {kind : BodyKind}

/-- No kind of the shape of `length n` reads a body from fewer than `n` octets. -/
theorem no_read_length {ch : Choices} {conn : ConnEnd} {n : Nat} {ah : Bytes}
    (hn : ¬ n ≤ ah.length) :
    ∀ k', kindShape (.length n) = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody ch true conn k' ah c t next tlen := by
  intro k' hk c t next tlen hrb
  cases k' <;> simp [kindShape] at hk
  subst hk
  exact hn (readBody_length_inv hrb)

/-- No kind of the shape of chunked reads a body where no chunked body is. -/
theorem no_read_chunked {ch : Choices} {conn : ConnEnd} {o : List TransferCoding} {ah : Bytes}
    (hnot : ¬ ∃ cb rest tlen, RecvChunked ch true ah cb rest tlen) :
    ∀ k', kindShape (.chunked o) = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody ch true conn k' ah c t next tlen := by
  intro k' hk c t next tlen hrb
  cases k' <;> simp [kindShape] at hk
  exact hnot (readBody_chunked_inv hrb)

/-- A body to the close is read only after a clean close. -/
theorem no_read_toClose {ch : Choices} {conn : ConnEnd} {kind : BodyKind} {ah : Bytes}
    (hk : toClose kind = true) (hc : conn ≠ .closed) :
    ∀ k', kindShape kind = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody ch true conn k' ah c t next tlen := by
  intro k' hs c t next tlen hrb
  cases kind <;> simp [toClose] at hk <;> cases k' <;> simp [kindShape] at hs
  · exact hc (readBody_untilClose_inv hrb)
  · exact hc (readBody_opaque_inv hrb)

end Decoded

/-! ## An unfinished head -/

/-! ## Giving up -/

/-- No octets: the start-line is unfinished. -/
theorem headOf_nil (ch : Choices) (isServer : Bool) : headOf ch isServer [] = .inStart [] := by
  unfold headOf
  obtain ⟨es, he, -, -, -⟩ := HeadFacts.dropEmptyLines_split ch (ch.emptyLinesBefore isServer) []
  have hD : dropEmptyLines ch (ch.emptyLinesBefore isServer) [] = [] :=
    (List.append_eq_nil_iff.mp he.symm).2
  rw [hD]
  rfl

end ClientFacts

end Http1Spec.Ref
