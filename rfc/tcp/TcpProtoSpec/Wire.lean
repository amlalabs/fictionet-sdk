import TcpProtoSpec

/-!
# The TCP wire format: properties of the decoder and the encoding relation

RFC 9293 §3.1 and §3.2 fix the segment format; `TcpProtoSpec.decode` is the
strict decoder, `Received` what a receiver may take, `Encodes` what a sender
may put on the wire.
-/

namespace TcpProtoSpec.Wire

open TcpProtoSpec

theorem tolerated_of_parse_le (n : Nat) : ∀ (bs : Bytes), bs.length ≤ n → ∀ os : List TcpOption,
    parseOptions bs = .ok os → OptionsTolerated bs os := by
  induction n with
  | zero =>
    intro bs hlen os h
    match bs with
    | [] =>
      rw [parseOptions.eq_1] at h
      cases h
      exact .nil
  | succ n ih =>
    intro bs hlen os h
    match bs with
    | [] =>
      rw [parseOptions.eq_1] at h
      cases h
      exact .nil
    | [k] =>
      rw [parseOptions.eq_2] at h
      by_cases hk : k = kindEol
      · simp only [hk, ↓reduceIte] at h
        cases h
        subst hk
        exact .eol []
      · simp only [hk, ↓reduceIte] at h
        by_cases hn : k = kindNop
        · simp only [hn, ↓reduceIte] at h
          cases h
          subst hn
          exact .nop .nil
        · simp only [hn, ↓reduceIte] at h
          cases h
    | k :: l :: body =>
      rw [parseOptions.eq_3] at h
      dsimp only at h
      by_cases hk : k = kindEol
      · simp only [hk, ↓reduceIte] at h
        subst hk
        split at h
        · cases h
          exact .eol _
        · cases h
      · simp only [hk, ↓reduceIte] at h
        by_cases hn : k = kindNop
        · simp only [hn, ↓reduceIte] at h
          subst hn
          exact .nop (ih _ (by simp at hlen ⊢; omega) os h)
        · simp only [hn, ↓reduceIte] at h
          by_cases hl : l.toNat < 2 ∨ body.length < l.toNat - 2
          · simp only [hl, ↓reduceIte] at h
            cases h
          · simp only [hl, ↓reduceIte] at h
            by_cases hw : wrongLength k l.toNat = true
            · simp only [hw, ↓reduceIte] at h
              cases h
            · simp only [hw] at h
              cases hrest : parseOptions (List.drop (l.toNat - 2) body) with
              | ok os' =>
                rw [hrest] at h
                cases h
                simp only [not_or, Nat.not_lt] at hl
                exact .option hk hn hl.1 hl.2 (by simpa using hw)
                  (ih _ (by simp at hlen ⊢; omega) os' hrest)
              | error e =>
                rw [hrest] at h
                cases h

/-- An option area the strict parser takes is one a receiver may take, with
the same options (`OptionsTolerated`; RFC 9293 §3.1: the receiver's latitude
only adds outcomes for areas the strict parser rejects). -/
theorem tolerated_of_parse (bs : Bytes) (os : List TcpOption) (h : parseOptions bs = .ok os) :
    OptionsTolerated bs os :=
  tolerated_of_parse_le bs.length bs (Nat.le_refl _) os h

/-- The receiver's latitude adds nothing on an area the strict parser takes:
every option list a receiver may take from it is the strict one. With
`tolerated_of_parse`, a well-formed option area has exactly one meaning. -/
theorem tolerated_unique {bs : Bytes} {os' : List TcpOption} (h : OptionsTolerated bs os') :
    ∀ os, parseOptions bs = .ok os → os' = os := by
  induction h with
  | nil =>
    intro os hp
    rw [parseOptions.eq_1] at hp
    cases hp
    rfl
  | eol rest =>
    intro os hp
    cases rest with
    | nil =>
      rw [parseOptions.eq_2] at hp
      simp only [↓reduceIte] at hp
      cases hp
      rfl
    | cons l body =>
      rw [parseOptions.eq_3] at hp
      simp only [↓reduceIte] at hp
      split at hp
      · cases hp; rfl
      · cases hp
  | @nop rest os'' _ ih =>
    intro os hp
    cases rest with
    | nil =>
      rw [parseOptions.eq_2] at hp
      simp only [show kindNop ≠ kindEol by decide, ↓reduceIte] at hp
      cases hp
      exact ih [] (by rw [parseOptions.eq_1])
    | cons l body =>
      rw [parseOptions.eq_3] at hp
      simp only [show kindNop ≠ kindEol by decide, ↓reduceIte] at hp
      exact ih os hp
  | @option k l body os'' hk hn h2 hlen hw _ ih =>
    intro os hp
    rw [parseOptions.eq_3] at hp
    dsimp only at hp
    have hl : ¬(l.toNat < 2 ∨ body.length < l.toNat - 2) := by omega
    simp only [hk, hn, hl, hw, ↓reduceIte, Bool.false_eq_true] at hp
    cases hrest : parseOptions (List.drop (l.toNat - 2) body) with
    | ok os2 =>
      rw [hrest] at hp
      cases hp
      rw [ih os2 hrest]
    | error e =>
      rw [hrest] at hp
      cases hp
  | @skipWrongLength k l body os'' hk hn h2 hlen hw _ _ =>
    intro os hp
    rw [parseOptions.eq_3] at hp
    dsimp only at hp
    have hl : ¬(l.toNat < 2 ∨ body.length < l.toNat - 2) := by omega
    simp only [hk, hn, hl, hw, ↓reduceIte] at hp
    cases hp
  | @stopIllegal k rest hk hn hill =>
    intro os hp
    cases rest with
    | nil =>
      rw [parseOptions.eq_2] at hp
      simp only [hk, hn, ↓reduceIte] at hp
      cases hp
    | cons l body =>
      rw [parseOptions.eq_3] at hp
      dsimp only at hp
      simp only [hk, hn, ↓reduceIte] at hp
      simp only at hill
      simp only [hill, ↓reduceIte] at hp
      cases hp

/-- **One meaning.** Octets that encode a segment encode only that segment. -/
theorem encodes_unique {net : Network} {s s' : Segment} {bs : Bytes}
    (h : Encodes net s bs) (h' : Encodes net s' bs) : s = s' := by
  have := h.1.symm.trans h'.1
  cases this
  rfl

/-- **The decoder accepts exactly the well-formed segments** (RFC 9293 §3.1,
§3.2): a length the IP layer can carry, a Data Offset of at least five words
that fits the segment, a checksum that verifies, and an option area the
option grammar takes; the segment is then the header, those options and the
data after the header. -/
theorem decode_ok_iff (net : Network) (bs : Bytes) (seg : Segment) :
    decode net bs = .ok seg ↔
      fixedHeaderLen ≤ bs.length ∧ bs.length ≤ maxSegmentLen net ∧
      5 ≤ (parseHeader bs).dataOffset ∧ 4 * (parseHeader bs).dataOffset ≤ bs.length ∧
      checksumOk net bs = true ∧
      ∃ os, parseOptions (optionArea bs) = .ok os ∧
        seg = { header := parseHeader bs, options := os, data := payload bs } := by
  unfold decode
  constructor
  · intro hd
    by_cases a1 : bs.length < fixedHeaderLen
    · simp [a1] at hd
    by_cases a2 : maxSegmentLen net < bs.length
    · simp [a1, a2] at hd
    by_cases a3 : (parseHeader bs).dataOffset < 5
    · simp [a1, a2, a3] at hd
    by_cases a4 : bs.length < 4 * (parseHeader bs).dataOffset
    · simp [a1, a2, a3, a4] at hd
    by_cases a5 : checksumOk net bs = true
    · simp only [a1, a2, a3, a4, a5, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hd
      cases hos : parseOptions (optionArea bs) with
      | ok os =>
        rw [hos] at hd
        cases hd
        exact ⟨by omega, by omega, by omega, by omega, a5, os, rfl, rfl⟩
      | error e =>
        rw [hos] at hd
        cases hd
    · simp [a1, a2, a3, a4, a5] at hd
  · rintro ⟨h1, h2, h3, h4, h5, os, hos, rfl⟩
    simp only [show ¬bs.length < fixedHeaderLen by omega, show ¬maxSegmentLen net < bs.length by omega,
      show ¬(parseHeader bs).dataOffset < 5 by omega,
      show ¬bs.length < 4 * (parseHeader bs).dataOffset by omega, h5, hos, ↓reduceIte, Bool.not_true,
      Bool.false_eq_true]

/-- **A well-formed segment has one meaning to a receiver.** When the strict
decoder takes the octets, the only segment a receiver may accept from them is
the decoded one (`Received` leaves latitude only for malformed option
areas). -/
theorem received_accept_iff_decode (net : Network) (bs : Bytes) (seg seg' : Segment)
    (hd : decode net bs = .ok seg) : Received net bs (.accept seg') ↔ seg' = seg := by
  obtain ⟨h1, h2, h3, h4, h5, os, hos, rfl⟩ := (decode_ok_iff net bs seg).1 hd
  constructor
  · rintro ⟨_, _, _, _, _, hh, hdata, htol⟩
    have := tolerated_unique htol os hos
    cases seg'
    simp_all
  · rintro rfl
    exact ⟨h1, h2, h3, h4, h5, rfl, rfl, tolerated_of_parse _ _ hos⟩

end TcpProtoSpec.Wire
