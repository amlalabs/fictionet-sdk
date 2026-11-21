import IpProtoSpec

/-!
# ICMP and ICMPv6 receivers that meet the protocol spec

`decodeIcmp4` (RFC 792, RFC 1122 3.2.2) and `decodeIcmp6` (RFC 4443 2.3, 2.4)
check the length the message type needs and the checksum, then give the
message its meaning. Each meets every clause of its receive contract
(`decodeIcmp4_contract`, `decodeIcmp6_contract`), accepts a concrete message
(`echo4_valid`, `echo6_valid`), and the receiver that rejects everything breaks
the contract (`icmp4_rejectAll_not_contract`, `icmp6_rejectAll_not_contract`).

The receivers accept exactly the messages that break no must-reject rule
(`decodeIcmp4_accepts_iff`, `decodeIcmp6_accepts_iff`), and every message an
originator encodes is accepted with the message it encodes
(`icmp4_encode_decode`, `icmp6_encode_decode`).
-/

namespace FictionetSpec.Ip
namespace Witness

/-! ## ICMP for IPv4 -/

theorem ite_some_isSome {α : Type} {c : Prop} [Decidable c] {a : α} {o : Option α}
    (h : o.isSome = true) : (if c then some a else o).isSome = true := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; exact h

theorem icmp4MinLength_ge (t : Nat) : 4 ≤ icmp4MinLength t := by
  unfold icmp4MinLength; split_ifs <;> omega

/-- RFC 792: a message too short for its type's format is truncated; RFC 792
"The checksum is the 16-bit ones's complement of the one's complement sum of
the ICMP message starting with the ICMP Type". -/
def decodeIcmp4 (m : Bytes) : Except Icmp4Error Icmp4Message :=
  if m.length < icmp4MinLength (icmpType m) then .error .truncated
  else if Wire.onesSum (toWire m) ≠ 65535 then .error .badChecksum
  else match icmp4Meaning m with
    | some x => .ok x
    | none => .error .truncated

theorem icmp4Meaning_some {m : Bytes} (h : ¬ m.length < icmp4MinLength (icmpType m)) :
    ∃ x, icmp4Meaning m = some x := by
  suffices some : (icmp4Meaning m).isSome = true from Option.isSome_iff_exists.mp some
  unfold icmp4Meaning
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  repeat (apply ite_some_isSome)
  rfl

theorem decodeIcmp4_contract : Icmp4ReceiverContract decodeIcmp4 where
  rejects_for_real_errors := by
    intro m e h
    unfold decodeIcmp4 at h
    split_ifs at h with h1 h2
    · cases h; exact h1
    · cases h
      exact ⟨Nat.le_trans (icmp4MinLength_ge _) (Nat.le_of_not_lt h1), h2⟩
    · obtain ⟨x, hx⟩ := icmp4Meaning_some h1
      rw [hx] at h; cases h
  rejects_when_required := by
    intro m e he mandatory
    unfold decodeIcmp4
    cases e with
    | truncated => simp only [show m.length < icmp4MinLength (icmpType m) from he, ↓reduceIte]
                   exact ⟨_, rfl⟩
    | badChecksum =>
      split_ifs with h1 h2
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact absurd (not_not.mp h2) he.2
    | _ => cases mandatory
  accepts_with_meaning := by
    intro m x h
    unfold decodeIcmp4 at h
    split_ifs at h with h1 h2
    cases hx : icmp4Meaning m with
    | none => rw [hx] at h; cases h
    | some y => rw [hx] at h; cases h; rfl
  accepts_valid := by
    intro m valid
    have c1 : ¬ m.length < icmp4MinLength (icmpType m) := valid .truncated
    have c2 : ¬ Wire.onesSum (toWire m) ≠ 65535 := fun h =>
      valid .badChecksum ⟨Nat.le_trans (icmp4MinLength_ge _) (Nat.le_of_not_lt c1), h⟩
    obtain ⟨x, hx⟩ := icmp4Meaning_some c1
    unfold decodeIcmp4
    simp only [c1, c2, ↓reduceIte, hx]
    exact ⟨x, rfl⟩

theorem decodeIcmp4_accepts_iff (m : Bytes) :
    (∃ x, decodeIcmp4 m = .ok x) ↔ ∀ e, Icmp4HasError m e → e.mandatory = false := by
  constructor
  · rintro ⟨x, h⟩ e he
    cases hm : e.mandatory with
    | false => rfl
    | true =>
      obtain ⟨e', h'⟩ := decodeIcmp4_contract.rejects_when_required m e he hm
      rw [h] at h'; cases h'
  · intro ok
    have c1 : ¬ m.length < icmp4MinLength (icmpType m) := fun h => by
      cases ok .truncated h
    have c2 : ¬ Wire.onesSum (toWire m) ≠ 65535 := fun h => by
      cases ok .badChecksum ⟨Nat.le_trans (icmp4MinLength_ge _) (Nat.le_of_not_lt c1), h⟩
    obtain ⟨x, hx⟩ := icmp4Meaning_some c1
    unfold decodeIcmp4
    simp only [c1, c2, ↓reduceIte, hx]
    exact ⟨x, rfl⟩

/-- Encoding then decoding: every message an originator emits (`Icmp4Encodes`)
is accepted with the message it encodes. -/
theorem icmp4_encode_decode {x : Icmp4Message} {m : Bytes} (h : Icmp4Encodes x m) :
    decodeIcmp4 m = .ok x := by
  obtain ⟨y, hy⟩ := decodeIcmp4_contract.accepts_valid m h.1
  have := decodeIcmp4_contract.accepts_with_meaning m y hy
  rw [h.2.1] at this
  cases this
  exact hy

/-- An Echo message (type 8, code 0, identifier 1, sequence 1, data "hi"). -/
def echo4 : Bytes := withChecksum [8, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69] 2

theorem echo4_valid : ∀ e, ¬ Icmp4HasError echo4 e := by
  intro e
  cases e <;> simp only [Icmp4HasError, ChecksumVerifies] <;> decide +kernel

theorem decodeIcmp4_accepts_echo :
    decodeIcmp4 echo4 = .ok (.echo 0 1 1 [0x68, 0x69]) := by
  decide +kernel

/-- The receiver that rejects everything breaks the contract. -/
theorem icmp4_rejectAll_not_contract (e : Icmp4Error) :
    ¬ Icmp4ReceiverContract (fun _ => .error e) := by
  intro c
  obtain ⟨x, h⟩ := c.accepts_valid echo4 echo4_valid
  cases h

/-! ## ICMPv6 -/

/-- RFC 4443 2.1 formats and 2.3 checksum over the pseudo-header. -/
def decodeIcmp6 (src dst : BitVec 128) (m : Bytes) : Except Icmp6Error Icmp6Message :=
  if m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) then .error .truncated
  else if Wire.onesSum (toWire (pseudoHeader6 src dst m.length nhIcmpv6 ++ m)) ≠ 65535 then
    .error .badChecksum
  else match icmp6Meaning m with
    | some x => .ok x
    | none => .error .truncated

theorem icmp6_min_ge (t : Nat) : 4 ≤ (if icmp6IsKnown t then 8 else 4) := by
  split <;> omega

theorem icmp6Meaning_some {m : Bytes}
    (h : ¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)) :
    ∃ x, icmp6Meaning m = some x := by
  suffices some : (icmp6Meaning m).isSome = true from Option.isSome_iff_exists.mp some
  unfold icmp6Meaning
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  repeat (apply ite_some_isSome)
  rfl

theorem decodeIcmp6_cases (s d : BitVec 128) (m : Bytes) :
    (m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) ∧
      decodeIcmp6 s d m = .error .truncated) ∨
    (¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) ∧
      ¬ Icmp6ChecksumVerifies s d m ∧ decodeIcmp6 s d m = .error .badChecksum) ∨
    (¬ m.length < (if icmp6IsKnown (icmpType m) then 8 else 4) ∧
      Icmp6ChecksumVerifies s d m ∧ ∃ x, icmp6Meaning m = some x ∧ decodeIcmp6 s d m = .ok x) := by
  unfold decodeIcmp6
  by_cases h1 : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    exact Or.inl ⟨h1, rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : Wire.onesSum (toWire (pseudoHeader6 s d m.length nhIcmpv6 ++ m)) ≠ 65535
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      obtain ⟨x, hx⟩ := icmp6Meaning_some h1
      exact Or.inr (Or.inr ⟨h1, not_not.mp h2, x, hx, by rw [hx]⟩)

theorem decodeIcmp6_contract : Icmp6ReceiverContract decodeIcmp6 where
  rejects_for_real_errors := by
    intro s d m e h
    rcases decodeIcmp6_cases s d m with ⟨h1, hd⟩ | ⟨h1, h2, hd⟩ | ⟨h1, h2, x, hx, hd⟩ <;>
      rw [hd] at h <;> cases h
    · exact h1
    · exact ⟨Nat.le_trans (icmp6_min_ge _) (Nat.le_of_not_lt h1), h2⟩
  rejects_when_required := by
    intro s d m e he mandatory
    rcases decodeIcmp6_cases s d m with ⟨h1, hd⟩ | ⟨h1, h2, hd⟩ | ⟨h1, h2, x, hx, hd⟩
    · exact ⟨_, hd⟩
    · exact ⟨_, hd⟩
    · cases e with
      | truncated => exact absurd he h1
      | badChecksum => exact absurd h2 he.2
      | undefinedCode => cases mandatory
  accepts_with_meaning := by
    intro s d m x h
    rcases decodeIcmp6_cases s d m with ⟨h1, hd⟩ | ⟨h1, h2, hd⟩ | ⟨h1, h2, y, hy, hd⟩ <;>
      rw [hd] at h <;> cases h
    exact hy
  accepts_valid := by
    intro s d m valid
    rcases decodeIcmp6_cases s d m with ⟨h1, hd⟩ | ⟨h1, h2, hd⟩ | ⟨h1, h2, y, hy, hd⟩
    · exact absurd h1 (valid .truncated)
    · exact absurd ⟨Nat.le_trans (icmp6_min_ge _) (Nat.le_of_not_lt h1), h2⟩ (valid .badChecksum)
    · exact ⟨y, hd⟩

theorem decodeIcmp6_accepts_iff (s d : BitVec 128) (m : Bytes) :
    (∃ x, decodeIcmp6 s d m = .ok x) ↔ ∀ e, Icmp6HasError s d m e → e.mandatory = false := by
  constructor
  · rintro ⟨x, h⟩ e he
    cases hm : e.mandatory with
    | false => rfl
    | true =>
      obtain ⟨e', h'⟩ := decodeIcmp6_contract.rejects_when_required s d m e he hm
      rw [h] at h'; cases h'
  · intro ok
    rcases decodeIcmp6_cases s d m with ⟨h1, hd⟩ | ⟨h1, h2, hd⟩ | ⟨h1, h2, y, hy, hd⟩
    · cases ok .truncated h1
    · cases ok .badChecksum ⟨Nat.le_trans (icmp6_min_ge _) (Nat.le_of_not_lt h1), h2⟩
    · exact ⟨y, hd⟩

theorem icmp6_encode_decode {s d : BitVec 128} {x : Icmp6Message} {m : Bytes}
    (h : Icmp6Encodes s d x m) : decodeIcmp6 s d m = .ok x := by
  obtain ⟨y, hy⟩ := decodeIcmp6_contract.accepts_valid s d m h.1
  have := decodeIcmp6_contract.accepts_with_meaning s d m y hy
  rw [h.2.1] at this
  cases this
  exact hy

/-- 2001:db8::1 and 2001:db8::2 (RFC 3849 documentation addresses). -/
def doc6a : BitVec 128 := 0x20010db8000000000000000000000001
def doc6b : BitVec 128 := 0x20010db8000000000000000000000002

/-- An Echo Request from `doc6a` to `doc6b` (type 128, code 0, identifier 1,
sequence 1, data "hi"), with its checksum over the pseudo-header. -/
def echo6 : Bytes :=
  (withChecksum (pseudoHeader6 doc6a doc6b 10 nhIcmpv6 ++ [128, 0, 0, 0, 0, 1, 0, 1, 0x68, 0x69])
    42).drop 40

theorem echo6_valid : ∀ e, ¬ Icmp6HasError doc6a doc6b echo6 e := by
  intro e
  cases e <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;>
    decide +kernel

theorem icmp6_rejectAll_not_contract (e : Icmp6Error) :
    ¬ Icmp6ReceiverContract (fun _ _ _ => .error e) := by
  intro c
  obtain ⟨x, h⟩ := c.accepts_valid doc6a doc6b echo6 echo6_valid
  cases h

end Witness
end FictionetSpec.Ip
