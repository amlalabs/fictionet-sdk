import IpProtoSpec

/-!
# An IPv4 receiver that meets the protocol spec

`decode4` reads a link payload the way RFC 791 3.1 and RFC 1122 3.2.1.1,
3.2.1.2 describe: length, version, header length, header checksum, Total
Length, then the options. It rejects only for a rule the octets break, it
rejects whenever a must-reject rule is broken, and every datagram that breaks
no rule is accepted with its meaning (`decode4_contract`). So the receive
rules of `Ipv4ReceiverContract` can all be met at once, by a decoder that
accepts datagrams (`decode4_accepts_example`).

The receiver that rejects everything breaks the contract
(`rejectAll_not_contract`): RFC 791 3.2 "must accept any datagram that it can
interpret".

The lemmas on the way say which octets the spec accepts: a datagram whose
meaning is undefined breaks a must-reject rule (`meaning_none_mustReject`), so
a receiver that meets the contract accepts exactly the octets that break no
must-reject rule, up to the may-reject rules it chooses to apply.
-/

namespace FictionetSpec.Ip
namespace Witness

/-! ## Option errors -/

/-- The errors that the options area produces. -/
def optionKind : Ipv4Error → Bool
  | .optionNoLength _ | .optionBadLength _ | .optionBadPointer _ | .optionBadFlag _
  | .optionNoRoom _ | .optionDuplicate _ | .twoSourceRoutes _ | .nonzeroPadding _ => true
  | _ => false

theorem hasError_option {b : Bytes} {e : Ipv4Error} {s : Bool} (k : optionKind e = true) :
    Ipv4HasError b e s ↔
      V4HeaderTrusted b ∧ Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e s := by
  cases e <;> simp [optionKind] at k <;> exact Iff.rfl

/-- Framing stops only on a missing or bad option length. -/
theorem frame_error_kind (pos : Nat) (l : Bytes) :
    ∀ e, (frameIpv4Options pos l).error = some e →
      optionKind e = true ∧ e.mandatory = true := by
  induction pos, l using frameIpv4Options.induct with
  | case1 pos => intro e h; simp [frameIpv4Options] at h
  | case2 pos t rest h0 =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, ↓reduceIte] at h; cases h
  | case3 pos t rest h0 h1 ih =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h1, ↓reduceIte] at h
    exact ih e h
  | case4 pos t h0 h1 =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, ↓reduceIte] at h
    cases h; simp [optionKind, Ipv4Error.mandatory]
  | case5 pos t h0 h1 len data bad =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, bad, ↓reduceIte] at h
    cases h; simp [optionKind, Ipv4Error.mandatory]
  | case6 pos t h0 h1 len data good ih =>
    intro e h; rw [frameIpv4Options.eq_def] at h; simp only [h0, h1, good, ↓reduceIte] at h
    exact ih e h

/-- Every error one option breaks is an option error and must be rejected. -/
theorem optionErrors_kind (pos : Nat) (r : RawOption) (s : Bool) (e : Ipv4Error)
    (h : e ∈ ipv4OptionErrors pos r s) : optionKind e = true ∧ e.mandatory = true := by
  have all : (ipv4OptionErrors pos r s).all (fun e => optionKind e && e.mandatory) = true := by
    unfold ipv4OptionErrors
    split
    · rfl
    · split_ifs <;> (try simp only [List.all_append]) <;> (try split_ifs) <;>
        simp [optionKind, Ipv4Error.mandatory]
  have := List.all_eq_true.mp all e h
  simpa using this

theorem interpretAll_ok {items : List (Nat × RawOption)} {s : Bool}
    {os : List (Nat × Ipv4Option)} (h : interpretAll items s = .ok os) :
    ∀ p r, (p, r) ∈ items → ipv4OptionErrors p r s = [] := by
  induction items generalizing os with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    unfold interpretAll interpretIpv4Option at h
    cases he : ipv4OptionErrors p0 r0 s with
    | cons e es => rw [he] at h; cases h
    | nil =>
      rw [he] at h
      cases ht : interpretAll tl s with
      | error e => rw [ht] at h; cases h
      | ok os' =>
        intro p r mem
        rcases List.mem_cons.mp mem with eq | mem'
        · cases eq; exact he
        · exact ih ht p r mem'

theorem interpretAll_error {items : List (Nat × RawOption)} {s : Bool} {e : Ipv4Error}
    (h : interpretAll items s = .error e) :
    ∃ p r, (p, r) ∈ items ∧ e ∈ ipv4OptionErrors p r s := by
  induction items with
  | nil => cases h
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    unfold interpretAll interpretIpv4Option at h
    cases he : ipv4OptionErrors p0 r0 s with
    | cons e' es =>
      rw [he] at h
      cases h
      exact ⟨p0, r0, List.mem_cons_self, by rw [he]; exact List.mem_cons_self⟩
    | nil =>
      rw [he] at h
      cases ht : interpretAll tl s with
      | error e' =>
        rw [ht] at h
        cases h
        obtain ⟨p, r, mem, err⟩ := ih ht
        exact ⟨p, r, List.mem_cons_of_mem _ mem, err⟩
      | ok os' => rw [ht] at h; cases h

/-! ## The receiver -/

/-- The options area of `b` as framed from header offset 20. -/
abbrev frame4 (b : Bytes) : OptionFraming := frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))

/-- RFC 791 3.1 and RFC 1122 3.2.1.1, 3.2.1.2, checked in order: the octets
hold a header, version 4, IHL at least 5, the header arrived, its checksum
verifies, Total Length covers the header and arrived, and the options frame
and interpret. Octets past Total Length are link padding. -/
def decode4 (b : Bytes) : Except Ipv4Error Ipv4Datagram :=
  if b.length < 20 then .error .truncated
  else if v4Version b ≠ 4 then .error .badVersion
  else if v4Ihl b < 5 then .error .badIhl
  else if b.length < v4HeaderLen b then .error .truncated
  else if Wire.onesSum (toWire (b.take (v4HeaderLen b))) ≠ 65535 then .error .badChecksum
  else if v4TotalLength b < v4HeaderLen b then .error .badTotalLength
  else if b.length < v4TotalLength b then .error .truncated
  else
    match (frame4 b).error with
    | some e => .error e
    | none =>
      match interpretAll (frame4 b).items with
      | .error e => .error e
      | .ok _ =>
        match ipv4Meaning b with
        | some d => .ok d
        | none => .error .truncated

/-- The checks `ipv4Meaning` makes give a meaning. -/
theorem meaning_some {b : Bytes} (len : 20 ≤ b.length) (ihl : 5 ≤ v4Ihl b)
    (hl : v4HeaderLen b ≤ v4TotalLength b) (tl : v4TotalLength b ≤ b.length)
    (framed : (frame4 b).error = none) {os : List (Nat × Ipv4Option)}
    (interpreted : interpretAll (frame4 b).items = .ok os) :
    ∃ d, ipv4Meaning b = some d := by
  simp only [frame4] at framed interpreted
  simp only [ipv4Meaning, ge_iff_le, len, ihl, hl, tl, framed, and_self, ↓reduceIte, interpreted]
  exact ⟨_, rfl⟩

/-- What an accepted datagram passed. -/
theorem decode4_ok {b : Bytes} {d : Ipv4Datagram} (h : decode4 b = .ok d) :
    20 ≤ b.length ∧ v4Version b = 4 ∧ 5 ≤ v4Ihl b ∧ v4HeaderLen b ≤ b.length ∧
    ChecksumVerifies (b.take (v4HeaderLen b)) ∧ v4HeaderLen b ≤ v4TotalLength b ∧
    v4TotalLength b ≤ b.length ∧ (frame4 b).error = none ∧
    (∃ os, interpretAll (frame4 b).items = .ok os) ∧ ipv4Meaning b = some d := by
  unfold decode4 at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7
  cases framed : (frame4 b).error with
  | some e => rw [framed] at h; cases h
  | none =>
    rw [framed] at h
    cases interpreted : interpretAll (frame4 b).items with
    | error e => rw [interpreted] at h; cases h
    | ok os =>
      rw [interpreted] at h
      cases meaning : ipv4Meaning b with
      | none => rw [meaning] at h; cases h
      | some d' =>
        rw [meaning] at h
        cases h
        exact ⟨by omega, by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5,
          by omega, by omega, rfl, ⟨os, rfl⟩, rfl⟩

/-- A datagram whose meaning is undefined breaks a must-reject rule. -/
theorem meaning_none_mustReject {b : Bytes} (h : ipv4Meaning b = none) : Ipv4MustReject b := by
  by_cases len : b.length < 20
  · exact ⟨.truncated, Or.inl len, rfl⟩
  by_cases ver : v4Version b ≠ 4
  · exact ⟨.badVersion, ⟨by omega, ver⟩, rfl⟩
  by_cases ihl : v4Ihl b < 5
  · exact ⟨.badIhl, ⟨by omega, ihl⟩, rfl⟩
  by_cases short : b.length < v4HeaderLen b
  · exact ⟨.truncated, Or.inr (Or.inl ⟨by omega, short⟩), rfl⟩
  by_cases sum : ¬ ChecksumVerifies (b.take (v4HeaderLen b))
  · exact ⟨.badChecksum, ⟨by omega, by omega, by omega, sum⟩, rfl⟩
  have trusted : V4HeaderTrusted b := ⟨by omega, by omega, by omega, by omega, not_not.mp sum⟩
  by_cases total : v4TotalLength b < v4HeaderLen b
  · exact ⟨.badTotalLength, ⟨trusted, total⟩, rfl⟩
  by_cases cut : b.length < v4TotalLength b
  · exact ⟨.truncated, Or.inr (Or.inr ⟨by omega, cut⟩), rfl⟩
  cases framed : (frame4 b).error with
  | some e =>
    obtain ⟨k, m⟩ := frame_error_kind _ _ e framed
    exact ⟨e, (hasError_option k).mpr ⟨trusted, Or.inl framed⟩, m⟩
  | none =>
    cases interpreted : interpretAll (frame4 b).items with
    | error e =>
      obtain ⟨p, r, mem, err⟩ := interpretAll_error interpreted
      obtain ⟨k, m⟩ := optionErrors_kind p r false e err
      exact ⟨e, (hasError_option k).mpr ⟨trusted, Or.inr (Or.inl ⟨p, r, mem, err⟩)⟩, m⟩
    | ok os =>
      obtain ⟨d, hd⟩ := meaning_some (by omega) (by omega) (by omega) (by omega) framed interpreted
      rw [h] at hd
      cases hd

/-- The receiver meets every clause of the IPv4 receive contract. -/
theorem decode4_contract : Ipv4ReceiverContract decode4 where
  rejects_for_real_errors := by
    intro b e h
    unfold decode4 at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7
    · cases h; exact Or.inl h1
    · cases h; exact ⟨by omega, h2⟩
    · cases h; exact ⟨by omega, h3⟩
    · cases h; exact Or.inr (Or.inl ⟨by omega, h4⟩)
    · cases h; exact ⟨by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩
    · cases h
      exact ⟨⟨by omega, by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩, h6⟩
    · cases h; exact Or.inr (Or.inr ⟨by omega, h7⟩)
    · have trusted : V4HeaderTrusted b :=
        ⟨by omega, by omega, by omega, by omega, by simpa [ChecksumVerifies] using h5⟩
      cases framed : (frame4 b).error with
      | some e' =>
        rw [framed] at h
        cases h
        exact (hasError_option (frame_error_kind _ _ e framed).1).mpr ⟨trusted, Or.inl framed⟩
      | none =>
        rw [framed] at h
        cases interpreted : interpretAll (frame4 b).items with
        | error e' =>
          rw [interpreted] at h
          cases h
          obtain ⟨p, r, mem, err⟩ := interpretAll_error interpreted
          exact (hasError_option (optionErrors_kind p r false e err).1).mpr
            ⟨trusted, Or.inr (Or.inl ⟨p, r, mem, err⟩)⟩
        | ok os =>
          rw [interpreted] at h
          obtain ⟨d, hd⟩ := meaning_some (by omega) (by omega) (by omega) (by omega)
            framed interpreted
          rw [hd] at h
          cases h
  rejects_when_required := by
    intro b ⟨e, he, mandatory⟩
    cases hd : decode4 b with
    | error e' => exact ⟨e', rfl⟩
    | ok d =>
      exfalso
      obtain ⟨len, ver, ihl, hl, sum, total, tl, framed, ⟨os, interpreted⟩, -⟩ := decode4_ok hd
      have clean := interpretAll_ok interpreted
      cases e with
      | truncated => rcases he with h | h | h <;> omega
      | badVersion => exact he.2 ver
      | badIhl => exact absurd he.2 (by omega)
      | badChecksum => exact he.2.2.2 sum
      | badTotalLength => exact absurd he.2 (by omega)
      | reservedFlag => cases mandatory
      | fragmentMisaligned => cases mandatory
      | optionDuplicate => cases mandatory
      | twoSourceRoutes => cases mandatory
      | nonzeroPadding => cases mandatory
      | optionNoLength p | optionBadLength p | optionBadPointer p | optionBadFlag p
      | optionNoRoom p =>
        obtain ⟨-, opts⟩ := he
        rcases opts with f | ⟨q, r, mem, err⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
        · simp only [frame4] at framed; rw [framed] at f; cases f
        · rw [clean q r mem] at err; cases err
        all_goals cases eq
  accepts_with_meaning := fun _ _ h => (decode4_ok h).2.2.2.2.2.2.2.2.2
  accepts_valid := by
    intro b valid
    have c1 : ¬ b.length < 20 := fun h => valid .truncated (Or.inl h)
    have c2 : ¬ v4Version b ≠ 4 := fun h => valid .badVersion ⟨by omega, h⟩
    have c3 : ¬ v4Ihl b < 5 := fun h => valid .badIhl ⟨by omega, h⟩
    have c4 : ¬ b.length < v4HeaderLen b := fun h =>
      valid .truncated (Or.inr (Or.inl ⟨by omega, h⟩))
    have c5 : ¬ Wire.onesSum (toWire (b.take (v4HeaderLen b))) ≠ 65535 := fun h =>
      valid .badChecksum ⟨by omega, by omega, by omega, h⟩
    have trusted : V4HeaderTrusted b := ⟨by omega, by omega, by omega, by omega, not_not.mp c5⟩
    have c6 : ¬ v4TotalLength b < v4HeaderLen b := fun h => valid .badTotalLength ⟨trusted, h⟩
    have c7 : ¬ b.length < v4TotalLength b := fun h =>
      valid .truncated (Or.inr (Or.inr ⟨by omega, h⟩))
    unfold decode4
    simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
    cases framed : (frame4 b).error with
    | some e =>
      exact absurd ((hasError_option (frame_error_kind _ _ e framed).1).mpr
        ⟨trusted, Or.inl framed⟩) (valid e)
    | none =>
      simp only
      cases interpreted : interpretAll (frame4 b).items with
      | error e =>
        obtain ⟨p, r, mem, err⟩ := interpretAll_error interpreted
        exact absurd ((hasError_option (optionErrors_kind p r false e err).1).mpr
          ⟨trusted, Or.inr (Or.inl ⟨p, r, mem, err⟩)⟩) (valid e)
      | ok os =>
        obtain ⟨d, hd⟩ := meaning_some (by omega) (by omega) (by omega) (by omega) framed interpreted
        simp only [hd]
        exact ⟨d, rfl⟩

/-- The receiver accepts exactly the octets that break no must-reject rule
and whose options are not refused: it rejects nothing the spec requires it to
accept, and accepts nothing the spec requires it to reject. -/
theorem decode4_accepts_iff (b : Bytes) :
    (∃ d, decode4 b = .ok d) ↔ ¬ Ipv4MustReject b := by
  constructor
  · rintro ⟨d, h⟩ must
    obtain ⟨e, he⟩ := decode4_contract.rejects_when_required b must
    rw [h] at he; cases he
  · intro ok
    cases hd : decode4 b with
    | ok d => exact ⟨d, rfl⟩
    | error e =>
      exfalso
      have he := decode4_contract.rejects_for_real_errors b e hd
      apply ok
      unfold decode4 at hd
      split_ifs at hd with h1 h2 h3 h4 h5 h6 h7 <;> (try (cases hd; exact ⟨_, he, rfl⟩))
      cases framed : (frame4 b).error with
      | some e' =>
        rw [framed] at hd
        cases hd
        exact ⟨e, he, (frame_error_kind _ _ e framed).2⟩
      | none =>
        rw [framed] at hd
        cases interpreted : interpretAll (frame4 b).items with
        | error e' =>
          rw [interpreted] at hd
          cases hd
          obtain ⟨p, r, mem, err⟩ := interpretAll_error interpreted
          exact ⟨e, he, (optionErrors_kind p r false e err).2⟩
        | ok os =>
          rw [interpreted] at hd
          cases meaning : ipv4Meaning b with
          | none => exact meaning_none_mustReject meaning
          | some d => rw [meaning] at hd; cases hd

/-! ## A datagram it accepts, and the receiver that rejects everything -/

/-- A 20-octet IPv4 header with no options and no data: version 4, IHL 5,
Total Length 20, TTL 64, protocol 17, from 192.0.2.1 to 192.0.2.2 (RFC 5737
documentation addresses), with its header checksum. -/
def example4 : Bytes :=
  withChecksum [0x45, 0, 0, 20, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10

/-- With IHL 5 the options area is empty, so no option rule is broken. -/
theorem optionsError_empty {e : Ipv4Error} {s : Bool} : ¬ Ipv4OptionsError [] e s := by
  intro h
  rcases h with f | ⟨_, _, mem, _⟩ | ⟨_, _, _, _, _, _, _, _, l, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, l, _, _, _⟩ | ⟨_, k, _, _⟩
  · simp [frameIpv4Options] at f
  · simp [frameIpv4Options] at mem
  · simp [frameIpv4Options] at l
  · simp [frameIpv4Options] at l
  · simp [frameIpv4Options] at k

theorem example4_valid : Ipv4Valid example4 := by
  intro e he
  have area : slice example4 20 (v4HeaderLen example4 - 20) = [] := by decide
  cases e with
  | truncated => revert he; simp only [Ipv4HasError]; decide +kernel
  | badVersion => revert he; simp only [Ipv4HasError]; decide +kernel
  | badIhl => revert he; simp only [Ipv4HasError]; decide +kernel
  | badTotalLength => revert he; simp only [Ipv4HasError, V4HeaderTrusted, ChecksumVerifies]; decide +kernel
  | badChecksum => revert he; simp only [Ipv4HasError, ChecksumVerifies]; decide +kernel
  | reservedFlag => revert he; simp only [Ipv4HasError, V4HeaderTrusted, ChecksumVerifies]; decide +kernel
  | fragmentMisaligned => revert he; simp only [Ipv4HasError, V4HeaderTrusted, ChecksumVerifies]; decide +kernel
  | _ => exact optionsError_empty (area ▸ he.2)

/-- `decode4` accepts a datagram. -/
theorem decode4_accepts_example : ∃ d, decode4 example4 = .ok d :=
  decode4_contract.accepts_valid _ example4_valid

/-- The receiver that rejects everything does nothing and fails the contract:
it must accept the valid datagram `example4`. -/
theorem rejectAll_not_contract (e : Ipv4Error) :
    ¬ Ipv4ReceiverContract (fun _ => .error e) := by
  intro c
  obtain ⟨d, h⟩ := c.accepts_valid _ example4_valid
  cases h

end Witness
end FictionetSpec.Ip
