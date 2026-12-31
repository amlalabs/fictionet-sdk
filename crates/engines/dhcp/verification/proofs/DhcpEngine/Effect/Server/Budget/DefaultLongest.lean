import DhcpEngine.Lemmas.Server.Lib

/-! # `budget::default_longest`, the one place proofs read it

`default_longest config code`: for a code the server recognizes, the length
of its default as one more than its length: 5 for option 28 (a pool's
broadcast address), else from `host_requirement_bytes` (0 when there is
none); 0 for a code it does not recognize.

Form: branching. `DefaultLongestRun` has one constructor per outcome and
`default_longest_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DhcpServerBudget

/-- How `default_longest` answers. -/
inductive DefaultLongestRun (c : server.config.Config) (code : U8) : Usize → Prop
  /-- A code the server does not recognize. -/
  | unrecognized (has : Codes.has c.rules.recognized code = ok false) : DefaultLongestRun c code
      0#usize
  /-- Option 28, recognized: a pool's broadcast address. -/
  | broadcast (has : Codes.has c.rules.recognized code = ok true) (h28 : code = 28#u8) :
      DefaultLongestRun c code 5#usize
  /-- Recognized, with no Host Requirements default. -/
  | absent (has : Codes.has c.rules.recognized code = ok true) (h28 : code ≠ 28#u8)
      (a : Array U8 4#usize) (bytes : host_requirement_bytes c.rules.host code = ok (0#usize, a)) :
      DefaultLongestRun c code 0#usize
  /-- Recognized, with a Host Requirements default of `n` octets. -/
  | present (has : Codes.has c.rules.recognized code = ok true) (h28 : code ≠ 28#u8) (n : Usize)
      (a : Array U8 4#usize) (bytes : host_requirement_bytes c.rules.host code = ok (n, a))
      (hn : n ≠ 0#usize) (x : Usize) (hx : n + 1#usize = ok x) : DefaultLongestRun c code x

/-- The effect lemma of `budget::default_longest`. -/
theorem default_longest_effect (c : server.config.Config) (code : U8) (x : Usize) :
    server.budget.default_longest c code = ok x ↔ DefaultLongestRun c code x := by
  unfold server.budget.default_longest
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
    cases b with
    | false =>
      simp at h
      subst h
      exact .unrecognized hb
    | true =>
      by_cases h28 : code = 28#u8
      · simp [h28] at h
        subst h
        exact .broadcast hb h28
      · simp only [h28, ↓reduceIte] at h
        obtain ⟨⟨n, a⟩, hn, h⟩ := bind_ok_iff.1 h
        by_cases h0 : n = 0#usize
        · subst h0
          simp at h
          subst h
          exact .absent hb h28 a hn
        · exact .present hb h28 n a hn h0 x (by simpa [h0] using h)
  · intro r
    cases r with
    | unrecognized hb => simp [hb]
    | broadcast hb h28 => subst h28; simp [hb]
    | absent hb h28 a hn => simp [hb, h28, hn]
    | present hb h28 n a hn h0 x hx => simp [hb, h28, hn, h0, hx]

end DhcpServerBudget
