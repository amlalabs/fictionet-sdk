module

public import DomainNames.Spec.Part
public import WirePrelude

section

@[expose] public section

namespace DomainNames
open Wire
/-- RFC 1123 section 2.1: no string of the dotted-decimal form, with or
without the final dot of an absolute name, is looked up in the Domain Name
System, and what is looked up is a host name. -/
theorem hostIdentity_name_not_dotted {s : Bytes} (h : hostIdentity s = .name) :
    dottedDecimalForm s = false ∧ absoluteHostName s = true ∧
    dottedDecimalForm (withoutRootDot s) = false := by
  cases hform : dottedDecimalForm s with
  | true =>
    cases h4 : dottedIPv4 s <;> simp [hostIdentity, hform, h4] at h
  | false =>
    cases hhost : hostName (withoutRootDot s) with
    | false => simp [hostIdentity, hform, hhost] at h
    | true =>
      cases hdot : dottedDecimalForm (withoutRootDot s) with
      | true => simp [hostIdentity, hform, hhost, hdot] at h
      | false => exact ⟨rfl, hhost, rfl⟩

/-- RFC 1123 section 2.1: every dotted-decimal address is recognized as one
before any lookup. -/
theorem hostIdentity_address {s : Bytes} (h : dottedIPv4 s = true) :
    hostIdentity s = .address := by
  have hf : dottedDecimalForm s = true := by
    simp only [dottedIPv4, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    simp only [dottedDecimalForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    exact ⟨h.1, fun p hp => (h.2 p hp).1⟩
  simp [hostIdentity, hf, h]

/-! Spec facts. These import no translation and do not claim implementation
refinement. A later implementation must discharge `Conforms` over Aeneas. -/

theorem caseEqual_refl (s : Bytes) : caseEqual s s = true := by
  simp [caseEqual]

theorem sameName_refl (n : Name) : sameName n n = true := by
  simp [sameName]

/-- RFC 6125 section 6.4.3: the wildcard can consume an empty or nonempty
run, while the enclosing hostname check forbids empty reference labels. -/
theorem StarExpansion.single (leading suffix run : Bytes)
    (hp : byte 42 ∉ leading) (hs : byte 42 ∉ suffix) :
    StarExpansion (leading ++ byte 42 :: suffix) (leading ++ run ++ suffix) := by
  induction leading with
  | nil => exact .star (StarExpansion.identity suffix hs)
  | cons c rest ih =>
    have hc : c ≠ byte 42 := by intro he; subst c; exact hp (by simp)
    have hr : byte 42 ∉ rest := by intro hm; exact hp (by simp [hm])
    simpa only [List.cons_append] using StarExpansion.literal hc (ih hr)

theorem wildcard_dnsId_example :
    dnsIdMatch wholeLeftmost (text "*.example.com") (text "foo.example.com") := by
  refine ⟨by decide +kernel,
    Or.inr ⟨by decide +kernel, by decide +kernel, by decide +kernel, Or.inl ?_⟩⟩
  have hp : labels (text "*.example.com") = [[byte 42], text "example", text "com"] := by
    decide +kernel
  have hr : labels (text "foo.example.com") = [text "foo", text "example", text "com"] := by
    decide +kernel
  rw [hp, hr]
  apply List.Forall₂.cons
  · have hs : canonical [byte 42] = [byte 42] := by decide +kernel
    rw [hs]
    simpa using (StarExpansion.star (run := canonical (text "foo")) .nil)
  · exact .cons (StarExpansion.identity _ (by decide +kernel))
      (.cons (StarExpansion.identity _ (by decide +kernel)) .nil)

theorem wildcard_does_not_span_labels :
    ¬ dnsIdMatch wholeLeftmost (text "*.example.com") (text "bar.foo.example.com") := by
  rintro ⟨_, h | ⟨_, _, _, h | h⟩⟩
  · have hf : hostName (text "*.example.com") = false := by decide +kernel
    rw [hf] at h
    simp at h
  · have hn := List.Forall₂.length_eq h
    have hf : (labels (text "*.example.com")).length = 3 ∧
        (labels (text "bar.foo.example.com")).length = 4 := by decide +kernel
    omega
  · have hf : wholeLeftmost.spanLabels = false := rfl
    simp [hf] at h

theorem oversized_wildcard_rejected (p : WildcardPolicy) (reference : Bytes) :
    ¬ dnsIdMatch p (List.replicate 64 (byte 42)) reference := by
  have hh : hostName (List.replicate 64 (byte 42)) = false := by decide +kernel
  have hn : nameValid (labels (List.replicate 64 (byte 42))) = false := by decide +kernel
  rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
  · exact Bool.false_ne_true (hh.symm.trans h)
  · exact Bool.false_ne_true (hn.symm.trans h)

theorem wildcard_does_not_match_parent :
    ¬ dnsIdMatch wholeLeftmost (text "*.example.com") (text "example.com") := by
  rintro ⟨_, h | ⟨_, _, _, h | h⟩⟩
  · have hf : hostName (text "*.example.com") = false := by decide +kernel
    rw [hf] at h
    simp at h
  · have hn := List.Forall₂.length_eq h
    have hf : (labels (text "*.example.com")).length = 3 ∧
        (labels (text "example.com")).length = 2 := by decide +kernel
    omega
  · have hf : wholeLeftmost.spanLabels = false := rfl
    simp [hf] at h

theorem no_commonName_with_dnsId (p : WildcardPolicy) (cn reference : Bytes)
    (allow srv uri app : Bool) :
    ¬ commonNameMatch p allow ⟨true, srv, uri, app⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem no_commonName_with_srvId (p : WildcardPolicy) (cn reference : Bytes)
    (allow dns uri app : Bool) :
    ¬ commonNameMatch p allow ⟨dns, true, uri, app⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem no_commonName_with_uriId (p : WildcardPolicy) (cn reference : Bytes)
    (allow dns srv app : Bool) :
    ¬ commonNameMatch p allow ⟨dns, srv, true, app⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem no_commonName_with_supported_applicationId (p : WildcardPolicy) (cn reference : Bytes)
    (allow dns srv uri : Bool) :
    ¬ commonNameMatch p allow ⟨dns, srv, uri, true⟩ cn reference := by
  simp [commonNameMatch, prohibitsCommonNameFallback]

theorem exact_dnsId_example :
    dnsIdMatch wholeLeftmost (text "WWW.Example.Com") (text "www.example.com") := by
  apply And.intro (by decide +kernel)
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩

end DomainNames

end
