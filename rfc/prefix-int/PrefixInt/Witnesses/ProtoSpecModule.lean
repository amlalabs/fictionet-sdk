module

public import PrefixInt.Facts.ProtoSpec

section

@[expose] public section

namespace PrefixInt
/-- C.1.1: 10 with a 5-bit prefix is the single octet 0x0a (the three "X"
bits shown as 0). -/
example : rfcEncode N5 0 10 = [0x0a] := by decide
example : Represents N5 [0x0a] 10 :=
  Represents.inPrefix (N := N5) 0x0a (by decide)

/-- C.1.2: 1337 with a 5-bit prefix is 0x1f 0x9a 0x0a. -/
example : rfcEncode N5 0 1337 = [0x1f, 0x9a, 0x0a] := by decide
example : Represents N5 [0x1f, 0x9a, 0x0a] 1337 := by
  have := Represents.extended (N := N5) 0x1f [0x9a, 0x0a] (by decide) (by decide)
  exact this

/-- C.1.3: 42 at an octet boundary (8-bit prefix) is the single octet 0x2a. -/
example : rfcEncode N8 0 42 = [0x2a] := by decide
example : Represents N8 [0x2a] 42 :=
  Represents.inPrefix (N := N8) 0x2a (by decide)

/-- Section 5.1, "an encoder to send a large number of zero values": a
padded representation of 31 with a 5-bit prefix is valid, and not
minimal. -/
example : Represents N5 [0x1f, 0x80, 0x80, 0x00] 31 := by
  have := Represents.extended (N := N5) 0x1f [0x80, 0x80, 0x00] (by decide) (by decide)
  exact this
example : ¬ IsMinimal [0x1f, 0x80, 0x80, 0x00] := by unfold IsMinimal; decide

/-- Sections 5.1 and 7.4, the padded-encoding attack: with an octet-length
limit of 3, an unfinished run 0x1f 0x80 0x80 0x80 already exceeds the limit
however it ends, so the decoder must report the decoding error, not ask for
more octets. -/
example (o : Outcome) (L : Limits) (hL : L.maxOctets = 3)
    (h : DecoderMust N5 L [0x1f, 0x80, 0x80, 0x80] o) : o = .decodingError := by
  have hn : ¬ HasRep N5 [0x1f, 0x80, 0x80, 0x80] := by
    rintro ⟨rep, v, rest, he, hr⟩
    cases hr with
    | inPrefix b hb =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he; exact absurd hb (by decide)
    | extended b cs hb hc =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      match cs, he, hc with
      | [], _, hc => simp [isContList] at hc
      | [c], he, hc =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he; exact absurd hc (by decide)
      | [c, d], he, hc =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he; exact absurd hc (by decide)
      | [c, d, e], he, hc =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, -⟩ := he; exact absurd hc (by decide)
      | _ :: _ :: _ :: _ :: _, he, _ => simp at he
  refine (h.2 hn).2 ?_
  intro ext v _ hw
  have := hw.2
  simp [hL] at this

end PrefixInt

end
