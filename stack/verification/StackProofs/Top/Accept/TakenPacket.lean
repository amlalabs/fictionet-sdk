import StackProofs.Acceptance.Messages

/-! # A whole IPv4 packet that the host takes

`TakenPacket held p`: a whole packet without options, for an address the host holds, from an address that a host may
take packets from (RFC 1122 3.2.1.3). A `PlainPacket` is one. -/

open Aeneas.Std

set_option autoImplicit false

namespace StackAccept

structure TakenPacket (held : List (Nat × Nat)) (p : List U8) : Prop where
  first : octet p 0 = 0x45
  total : word p 2 = p.length
  least : 20 ≤ p.length
  whole : word p 6 % 16384 = 0
  sum : sum16 (p.take 20) % 65535 = 0
  to_ : long p 16 ∈ held.map Prod.fst
  /-- The source is no loopback address, no group and not the limited broadcast address. -/
  single : long p 12 / 2 ^ 24 ≠ 127 ∧ long p 12 / 2 ^ 28 ≠ 14 ∧ long p 12 ≠ 2 ^ 32 - 1
  other : long p 12 ∉ held.map Prod.fst
  /-- It is no directed broadcast address of the host. -/
  narrow : ∀ c ∈ held, Shares false c (long p 12) → c.2 < 31 → long p 12 % 2 ^ (32 - c.2) ≠ 2 ^ (32 - c.2) - 1

theorem PlainPacket.taken {held : List (Nat × Nat)} {most : Nat} {p : List U8} (plain : PlainPacket held most p) :
    TakenPacket held p := by
  obtain ⟨first, -, total, least, -, whole, -, sum, to_, -, loop, low, other, -, last⟩ := plain
  exact ⟨first, total, least, by omega, sum, to_, by omega, other, fun c inside share short =>
    (last c inside share short).2⟩

end StackAccept
