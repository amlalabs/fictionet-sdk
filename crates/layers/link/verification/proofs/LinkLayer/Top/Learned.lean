import LinkLayer.Effect.ForgetFailure
import RfcFormLinkCalls.Memory

/-! # What teaching the link an ARP pair does

`Learned` says what `Link::learn` leaves of the table for every pair, those it ignores included.

RFC 826, verbatim:

  If the pair <protocol type, sender protocol address> is
      already in my translation table, update the sender
      hardware address field of the entry with the new
      information in the packet and set Merge_flag to true.
  If Merge_flag is false, add the triplet <protocol type,
          sender protocol address, sender hardware address> to
          the translation table.

RFC 1122 section 2.3.2.1 lets no request for one address go within a second of the last, so a row asked
for less than a second ago is not forgotten. `rfc/link/DEVIATIONS.md` has the rest: "ARP merge lock time
with gratuitous-ARP override" (a pair that changed less than a second ago keeps its hardware address) and
"Bounded ARP table: peer places give way first" (a new pair takes a free place, else the least recently
updated one a peer made; one this host resolved never gives way to it). A lookup whose request is not written
yet does not hold its place against a taught pair. A multicast or broadcast address
has no pair: RFC 1112 section 6.4 and RFC 1122 section 3.2.1.3 fix its hardware address. A pair that is not merged
ends the hold after a failed lookup of its address, with or without a place for it (`unfailed`).

`Learned` names the rows of the table and what a send reads of them (`Link::lookup`), and no other
function of the code. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open _root_.Link.Calls (LinkMemory)

set_option autoImplicit false

namespace LinkLearn

variable {m : LinkMemory}

/-- The rows of the ARP table. -/
def rows (s : m.State) : List Neighbour := LinkMemory.rows s

/-- `address` is no neighbour's: multicast, the limited broadcast, or a directed broadcast set for the
interface (RFC 1122 3.2.1.3: its host number, of two bits or more, is all ones). -/
def Group (s : m.State) (address : U32) : Prop :=
  address.val / 2 ^ 28 = 14 ∨ address.val = 2 ^ 32 - 1 ∨
    address.val % 4 = 3 ∧ address ∈ s.ipv4_broadcasts.val.take s.broadcasts_len.val

/-- The row `n` has a hardware address that is not out of date at `t`. -/
def Live (n : Neighbour) (t : U64) : Prop := n.kept = .Resolved ∧ t.val < n.until.val

/-- No request for the address of `n` went within the second before `t`. -/
def Spaced (n : Neighbour) (t : U64) : Prop :=
  match n.asked with
  | .Never => True
  | .At asked => asked.val + 1000 ≤ t.val

/-- The row `n` holds nothing the link still needs at `t`: it is empty, or it is out of date and
spaced. -/
def Free (n : Neighbour) (t : U64) : Prop :=
  n.kept = .Empty ∨ Spaced n t ∧ n.until.val ≤ t.val ∧ n.kept = .Resolved

/-- The row `n` may be given up at `t` for a pair a peer or the user gives: free, or a live and spaced
one that a peer made. -/
def GivesWay (n : Neighbour) (t : U64) : Prop :=
  Free n t ∨ Live n t ∧ Spaced n t ∧ n.origin = .Peer

/-- The row `n` is a lookup that has no answer yet: its next request is still to be written, or it went out. -/
def Waiting (n : Neighbour) : Prop := n.kept = .Wanted ∨ n.kept = .Unresolved

/-- The row `n` is a lookup whose request is not written yet, spaced at `t`. -/
def Unasked (n : Neighbour) (t : U64) : Prop := n.kept = .Wanted ∧ Spaced n t

/-- The row for `address` at `mac`, taken at `t` over the row `n`: its place goes on remembering the
failure of a resolution. -/
def taught (s : m.State) (n : Neighbour) (address : U32) (mac : Std.Array U8 6#usize) (t : U64) (asked : When)
    (origin : Origin) : Neighbour :=
  { kept := .Resolved, address, link := mac, «until» := core.num.U64.saturating_add t s.keep_ms
    updated := t, changed := t, confirmed := true, sent := 0#u8, want := .No, asked, origin, failed := n.failed }

/-- What teaching `address` at `mac` at `t` makes of the table. -/
inductive Table (s : m.State) (t : U64) (address : U32) (mac : Std.Array U8 6#usize) :
    List Neighbour → Prop
  | group (group : Group s address) : Table s t address mac (rows s)
  /-- It changed less than a second ago and has another address: it stays. -/
  | locked {i : Nat} {n : Neighbour} (one : ¬ Group s address) (at_ : (rows s)[i]? = some n)
      (named : n.address = address) (live : Live n t) (other : n.link ≠ mac)
      (recent : t.val < min (n.changed.val + 1000) U64.max) : Table s t address mac (rows s)
  | merged {i : Nat} {n : Neighbour} (one : ¬ Group s address) (at_ : (rows s)[i]? = some n)
      (named : n.address = address) (live : Live n t)
      (free : n.link = mac ∨ min (n.changed.val + 1000) U64.max ≤ t.val) :
      Table s t address mac ((rows s).set i
        { n with link := mac, «until» := core.num.U64.saturating_add t s.keep_ms, updated := t
                 changed := t, confirmed := true })
  /-- The address has a row, out of date or waiting for an answer: the pair goes there. -/
  | renewed {i : Nat} {n : Neighbour} (one : ¬ Group s address) (at_ : (rows s)[i]? = some n)
      (named : n.address = address) (used : n.kept ≠ .Empty) (stale : ¬ Live n t) :
      Table s t address mac
        (((rows s).map (unfailed address)).set i (taught s (unfailed address n) address mac t n.asked n.origin))
  /-- A new address: a free place, else that of a lookup whose request is not written, else the live one that
  gives way and runs out first. -/
  | added {i : Nat} {n : Neighbour} (one : ¬ Group s address)
      (new : ∀ m ∈ rows s, m.kept ≠ .Empty → m.address ≠ address) (at_ : (rows s)[i]? = some n)
      (first : Free n t ∨ (∀ m ∈ rows s, ¬ Free m t) ∧
        (Unasked n t ∨ GivesWay n t ∧ ∀ m ∈ rows s, ¬ Unasked m t ∧ (GivesWay m t → n.until.val ≤ m.until.val))) :
      Table s t address mac
        (((rows s).map (unfailed address)).set i (taught s (unfailed address n) address mac t .Never .Peer))
  /-- A new address, no place gives way and no lookup's request waits: it is not taken. -/
  | full (one : ¬ Group s address) (new : ∀ m ∈ rows s, m.kept ≠ .Empty → m.address ≠ address)
      (none : ∀ m ∈ rows s, ¬ GivesWay m t ∧ ¬ Unasked m t) :
      Table s t address mac ((rows s).map (unfailed address))

/-- `s'` is `s` after `address` was taught at `mac` at `t`: the table is as `Table` says, a send reads
that table for every address (`Link::lookup`), its next ARP work is due no later, and nothing else moved. -/
structure Learned (s : m.State) (t : U64) (address : U32) (mac : Std.Array U8 6#usize) (s' : m.State) :
    Prop where
  table : Table s t address mac (rows s')
  read : ∀ other, ∃ found, Link.lookup m.mem s' other t = ok found ∧
    ∀ link, found = some link ↔ ∃ n ∈ rows s', n.address = other ∧ Live n t ∧ n.link = link
  rest : s' = { s with
    neighbours := s'.neighbours, neighbours_used := s'.neighbours_used
    neighbour_hint := s'.neighbour_hint, arp_due := s'.arp_due }
  sooner : s'.arp_due.val ≤ s.arp_due.val

end LinkLearn
