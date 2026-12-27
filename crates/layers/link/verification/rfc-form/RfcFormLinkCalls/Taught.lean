import RfcFormLinkCalls.Reached
import Link.Spec.ArpTable

/-! # What teaching the link an ARP pair does

`TaughtRule` says it with `Arp.learned`, `Arp.InDate`, `Arp.Remembers` (RFC 826; RFC 1122 2.3.2.1) and `Arp.Resolves`
(RFC 826, Packet Generation). The table of this link has a fixed number of places: `HasPlace` says when there is one for
the pair, and `GivenUp` which pair is given up without one ("Bounded ARP table" in `rfc/link/DEVIATIONS.md`). That a pair
the user gives waits out the lock time, and what a group address gets, is our choice ("Taught ARP pairs" there). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace Link
namespace Calls

/-- The IPv4 pair <`address`, `mac`>. -/
def entryOf (address : U32) (mac : Std.Array U8 6#usize) : Arp.Entry :=
  ⟨Eth.etherTypeIPv4, linkBytes4 address, mac.val.map ofWire⟩

/-- The pair of a row at `t`, with the time of its last update: none without a hardware address, or out of date. -/
def pairAt (t : Nat) (n : Neighbour) : Option (Arp.Entry × Nat) :=
  match n.kept with
  | .Resolved => if t < n.until.val then some (entryOf n.address n.link, n.updated.val) else none
  | _ => none

/-- The translation table at `t`. -/
def tableAt (s : LinkOfArrays) (t : Nat) : Arp.TimedTable := s.neighbours.val.filterMap (pairAt t)

/-- The ARP requests the link remembers. -/
def requestsKept (s : LinkOfArrays) : List (Bytes × Nat) :=
  s.neighbours.val.filterMap fun n =>
    match n.asked with
    | .At asked => some (linkBytes4 n.address, asked.val)
    | .Never => none

/-- `address` is no station's: a multicast address, the limited broadcast, or a directed broadcast of the interface. Its
hardware address is fixed and no pair gives it: Linux `arp_constructor` asks `arp_mc_map` for a multicast address and
takes the broadcast address of the device for a broadcast (RFC 1112 6.4 and RFC 894, `Eth.SendsIpv4`). -/
def OfGroup (s : LinkOfArrays) (address : U32) : Prop :=
  address.val / 2 ^ 28 = 14 ∨ address.val = 2 ^ 32 - 1 ∨
    address.val % 4 = 3 ∧ address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val

/-- The table has a place for `address` at `t`: the one it has, one never used, or one with no pair in date, no
resolution under way and no request within the last second. -/
def HasPlace (s : LinkOfArrays) (t : Nat) (address : U32) : Prop :=
  ∃ n ∈ s.neighbours.val,
    (n.kept ≠ .Empty ∧ n.address = address) ∨ (n.kept = .Empty ∧ n.until.val = 0) ∨
      (n.kept ≠ .Unresolved ∧ n.until.val ≤ t ∧ ∀ asked, n.asked = .At asked → asked.val + 1000 ≤ t)

/-- `x` is a pair in date at `t` that a peer made, and no request for its address went within the last second. -/
def GivesWay (s : LinkOfArrays) (t : Nat) (x : Arp.Entry × Nat) : Prop :=
  ∃ n ∈ s.neighbours.val, pairAt t n = some x ∧ n.origin = .Peer ∧ ∀ asked, n.asked = .At asked → asked.val + 1000 ≤ t

/-- `x` is the pair the table is without once it was taught the pair of `e` at `t` and had no place for it: of those that
give way the least recently updated, and the taught pair itself when none does. A pair this host resolved never gives
way to it. -/
def GivenUp (s : LinkOfArrays) (t : Nat) (e : Arp.Entry) (x : Arp.Entry × Nat) : Prop :=
  (GivesWay s t x ∧ ∀ y, GivesWay s t y → x.2 ≤ y.2) ∨ ((∀ y, ¬ GivesWay s t y) ∧ x = (e, t))

/-- The table once `address` was taught at `mac` at `t`. With a place for the pair it is the one of RFC 826. Without one
it is that table but for the pair given up. -/
def TableTaught (s : LinkOfArrays) (t : Nat) (address : U32) (mac : Std.Array U8 6#usize) (after : Arp.TimedTable) : Prop :=
  let learned := Arp.learned LOCK_MS.val t (tableAt s t) (entryOf address mac)
  (HasPlace s t address → ∀ x, x ∈ after ↔ x ∈ learned) ∧
    (¬ HasPlace s t address → ∃ lost, GivenUp s t (entryOf address mac) lost ∧ ∀ x, x ∈ after ↔ x ∈ learned ∧ x ≠ lost)

/-- `s'` is `s` after `address` was taught at `mac` at `t`, and `merged` is what the call answered. -/
structure Taught (s : LinkOfArrays) (t : U64) (address : U32) (mac : Std.Array U8 6#usize) (merged : Bool)
    (s' : LinkOfArrays) : Prop where
  group : OfGroup s address → ∀ x, x ∈ tableAt s' t.val ↔ x ∈ tableAt s t.val
  station : ¬ OfGroup s address → TableTaught s t.val address mac (tableAt s' t.val)
  /-- The answer is RFC 826's Merge_flag. -/
  flag : ¬ OfGroup s address → (merged = true ↔ ∃ x ∈ tableAt s t.val, Arp.SamePair (entryOf address mac) x)
  /-- The timeout of the pair starts at `t`. -/
  timeout : (entryOf address mac, t.val) ∈ tableAt s' t.val → ∀ later : U64, t.val ≤ later.val → later.val < U64.max →
    ((entryOf address mac, t.val) ∈ tableAt s' later.val ↔
      Arp.InDate s.keep_ms.val later.val (entryOf address mac, t.val))
  /-- No other pair is kept for longer. -/
  others : ∀ later : U64, t.val ≤ later.val → ∀ x ∈ tableAt s' later.val,
    ¬ Arp.SamePair (entryOf address mac) x → x ∈ tableAt s later.val
  requests : Arp.Remembers t.val (requestsKept s) (requestsKept s')
  /-- A send reads this table. -/
  read : ∀ other : U32, ∃ found, Link.lookup ArraysMemory s' other t = ok found ∧
    ∀ (station : Arp.Station) (link : Std.Array U8 6#usize), found = some link ↔
      Arp.Resolves station ((tableAt s' t.val).map (·.1)) Eth.etherTypeIPv4 (linkBytes4 other) (.inl (link.val.map ofWire))

/-- **What teaching the link an ARP pair does**, in every state public calls lead to. `t` is no earlier than the link's
own clock. It is not the last number either, which stands for no time: the link's other calls take that as the number
before it (`Machines.callNow`), and `Link::learn` does not, so there it replaces a pair updated less than a second ago.
That is a defect, open and named in `rfc/link/DEVIATIONS.md`, "Taught ARP pairs". -/
def TaughtRule (learn : LinkOfArrays → U32 → Std.Array U8 6#usize → U64 → Insert → Announced → Result (Bool × LinkOfArrays)) :
    Prop :=
  ∀ (s : LinkOfArrays) (t : U64) (address : U32) (mac : Std.Array U8 6#usize), Reached s → s.now.val ≤ t.val →
    t.val < U64.max → ∃ merged s', learn s address mac t .Yes .No = ok (merged, s') ∧ Taught s t address mac merged s'

end Calls
end Link
