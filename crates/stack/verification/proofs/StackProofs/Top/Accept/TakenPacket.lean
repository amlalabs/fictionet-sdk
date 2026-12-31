import StackProofs.Top.Accept.MessagesWire

/-! # A whole IPv4 packet that the host takes

`TakenPacket held p`: a whole packet without options, for an address the host holds, from an address that a host may
take packets from (RFC 1122 3.2.1.3). A `PlainPacket` is one. What Link padded it with may follow (`TakenPacket.padded`). -/

open Aeneas.Std

set_option autoImplicit false

namespace StackAccept

structure TakenPacket (held : List (Nat × Nat)) (p : List U8) : Prop where
  first : octet p 0 = 0x45
  total : word p 2 ≤ p.length
  least : 20 ≤ word p 2
  whole : word p 6 % 16384 = 0
  sum : sum16 (p.take 20) % 65535 = 0
  to_ : long p 16 ∈ held.map Prod.fst
  /-- The source is no loopback address, no group, not the limited broadcast address and not that of the Link-Local prefix. -/
  single : long p 12 / 2 ^ 24 ≠ 127 ∧ long p 12 / 2 ^ 28 ≠ 14 ∧ long p 12 ≠ 2 ^ 32 - 1 ∧ long p 12 ≠ 0xA9FEFFFF
  other : long p 12 ∉ held.map Prod.fst
  /-- It is no directed broadcast address of the host. -/
  narrow : ∀ c ∈ held, Shares false c (long p 12) → c.2 < 31 → long p 12 % 2 ^ (32 - c.2) ≠ 2 ^ (32 - c.2) - 1

theorem PlainPacket.taken {held : List (Nat × Nat)} {most : Nat} {p : List U8} (plain : PlainPacket held most p) :
    TakenPacket held p := by
  obtain ⟨first, -, total, least, -, whole, -, sum, to_, -, loop, low, _, other, -, last⟩ := plain
  exact ⟨first, total.le, total ▸ least, by omega, sum, to_, by omega, other, fun c inside share short =>
    (last c inside share short).2⟩

/-- Nothing follows a plain packet. -/
theorem PlainPacket.uncut {held : List (Nat × Nat)} {most : Nat} {p : List U8} (plain : PlainPacket held most p) :
    p.take (word p 2) = p := by
  rw [plain.2.2.1, List.take_length]

variable {held : List (Nat × Nat)} {p : List U8}

theorem TakenPacket.long (plain : TakenPacket held p) : 20 ≤ p.length := plain.least.trans plain.total

/-- The header is the same without the padding. -/
theorem TakenPacket.cut (plain : TakenPacket held p) {i : Nat} (inside : i + 4 ≤ 20) :
    StackAccept.long (p.take (word p 2)) i = StackAccept.long p i := by
  have least := plain.least
  generalize word p 2 = total at least ⊢
  have octets (k : Nat) (small : k < 20) : octet (p.take total) k = octet p k := by
    simp [octet, small.trans_le least]
  simp (disch := omega) only [StackAccept.long, word, octets]

/-- The host takes a packet with padding behind it too. -/
theorem TakenPacket.padded (plain : TakenPacket held p) (pad : List U8) : TakenPacket held (p ++ pad) := by
  have octets (i : Nat) (inside : i < 20) : octet (p ++ pad) i = octet p i := octet_append pad (inside.trans_le plain.long)
  have words (i : Nat) (inside : i < 19) : word (p ++ pad) i = word p i := by
    rw [word, word, octets i (by omega), octets (i + 1) (by omega)]
  have longs (i : Nat) (inside : i < 17) : StackAccept.long (p ++ pad) i = StackAccept.long p i := by
    rw [StackAccept.long, StackAccept.long, words i (by omega), words (i + 2) (by omega)]
  obtain ⟨first, total, least, whole, sum, to_, single, other, narrow⟩ := plain
  exact ⟨by rwa [octets 0 (by decide)], by rw [words 2 (by decide), List.length_append]; omega, by rwa [words 2 (by decide)],
    by rwa [words 6 (by decide)], by rwa [List.take_append_of_le_length (least.trans total)], by rwa [longs 16 (by decide)],
    by rwa [longs 12 (by decide)], by rwa [longs 12 (by decide)], by rwa [longs 12 (by decide)]⟩

end StackAccept
