import Charsets.Idna
import X509.Facts.ProtoSpec
import X509.Spec.Internationalized

section

namespace X509Spec
open Charsets.Idna Charsets.Punycode
/- RFC text (verbatim):
RFC 3987 3.1:
   The ToASCII operation may fail, but this would mean that the IRI
   cannot be resolved.  This conversion SHOULD be used when the goal is
   to maximize interoperability with legacy URI resolvers.  For example,
   the IRI

   "http://r&#xE9;sum&#xE9;.example.org"

   may be converted to

   "http://xn--rsum-bpad.example.org"

   instead of

   "http://r%C3%A9sum%C3%A9.example.org".
-/
/-- Step 2 percent-encodes the ireg-name of the RFC 3987 3.1 example; 7.4
excludes the "xn--rsum-bpad" alternative. -/
theorem iriStep2_resume :
    iriStep2 (ascii "http://r" ++ [0xE9] ++ ascii "sum" ++ [0xE9] ++ ascii ".example.org") =
      ascii "http://r%C3%A9sum%C3%A9.example.org" := by
  decide

/- RFC text (verbatim):
RFC 3986 5.2.4:
       1 :                         /a/b/c/./../../g
       2E:   /a                    /b/c/./../../g
       2E:   /a/b                  /c/./../../g
       2E:   /a/b/c                /./../../g
       2B:   /a/b/c                /../../g
       2C:   /a/b                  /../g
       2C:   /a                    /g
       2E:   /a/g

      STEP   OUTPUT BUFFER         INPUT BUFFER

       1 :                         mid/content=5/../6
       2E:   mid                   /content=5/../6
       2E:   mid/content=5         /../6
       2C:   mid                   /6
       2E:   mid/6
-/
theorem removeDotSegments_examples :
    removeDotSegments (ascii "/a/b/c/./../../g") = ascii "/a/g" ∧
    removeDotSegments (ascii "mid/content=5/../6") = ascii "mid/6" := by
  decide

/- No RFC rule: a character of labels joined by "." is the "." or a
character of one of the labels. -/
theorem mem_intercalate_dot {c : Nat} :
    ∀ {ls : List (List Nat)}, c ∈ [46].intercalate ls → c = 46 ∨ ∃ l ∈ ls, c ∈ l
  | [], h => by simp at h
  | [l], h => by simp at h; exact Or.inr ⟨l, by simp, h⟩
  | l :: l2 :: rest, h => by
    simp only [List.intercalate_cons_cons, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨l, by simp, h⟩
    · exact Or.inl h
    · rcases mem_intercalate_dot h with h | ⟨l', hl', h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', h'⟩

/- No RFC rule: quoted text of qtextSMTP and quoted pairs holds no
backspace. -/
theorem quoted_no_backspace {inner : List Nat} (hq : Quoted IsQtextSmtpUtf8 inner) : 8 ∉ inner := by
  induction hq with
  | nil => simp
  | char hc _ ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · subst h
      rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    · exact ih h
  | pair h1 _ _ ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · omega
    · rcases List.mem_cons.mp h with h | h
      · omega
      · exact ih h

/- RFC text (verbatim):
RFC 6530 10.1:
   was permitted by RFC 821 [RFC0821] but is prohibited by RFC 5321
   because it requires a backspace character (a prohibited C0 control).
   Because RFC 5321 (and its predecessor, RFC 2821) prohibit the use of
   this character in ASCII mailbox names and it is even more problematic
   (for canonicalization and normalization reasons) in non-ASCII
   strings, backspace MUST NOT appear in SMTPUTF8 mailbox names.
-/
/-- A local part of this syntax holds no backspace (U+0008). -/
theorem utf8LocalPart_no_backspace {s : List Nat} (h : Utf8LocalPart s) : 8 ∉ s := by
  rcases h with ⟨atoms, _, hatoms, rfl⟩ | ⟨inner, rfl, hq⟩
  · intro hb
    rcases mem_intercalate_dot hb with h46 | ⟨a, ha, h8⟩
    · exact absurd h46 (by decide)
    · rcases (hatoms a ha).2 8 h8 with hat | hu
      · simp [isAtext, isAlpha, isDigit, isUpper, isLower] at hat
      · exact absurd hu.1 (by decide)
  · intro hb
    simp only [List.mem_cons, List.mem_append] at hb
    rcases hb with (h | h) | h
    · exact absurd h (by decide)
    · exact quoted_no_backspace hq h
    · simp at h

end X509Spec

end
