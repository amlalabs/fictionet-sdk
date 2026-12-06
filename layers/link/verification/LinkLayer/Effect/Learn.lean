import FictionetLayerLink
import ReceiveBufferProofs
import Library
import CodecMeaning.Equality

/-! # `Link::learn`, the one place proofs read it

`learn` is RFC 826's merge of a sender into the ARP cache at `now`. An IPv4
group address is never learned. When the address is held, its link address
becomes `link`, its timeout restarts (RFC 1122 section 2.3.2.1) and its
update time becomes `now`, unless the lock holds (`learnLocks`: not an
announcement, another link address, less than `LOCK_MS` since its update;
call 7, rfc/link DEVIATIONS.md), when nothing changes; the answer (the merge
flag) is `true` either way. Otherwise, when `insert`, the triplet
takes the address's own place, keeping its spacing and who made it, or the
place `Link::place_for` gives a peer's packet (a free one, else the peer's
least recently updated; call 6, rfc/link DEVIATIONS.md); with none it is not
kept: a peer's packet never takes this host's place. The answer is then
`false`.

`learn_effect` states a run as `LearnRun`. It is the only proof that unfolds
`Link.learn`. `learnUntil` is the timeout the body computes and
`learnedRow` the row it writes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 Ow : Type} (mem : memory.Memory M A N O N6 R6 Ow)

/-- Until when a link address learned at `now` is kept. -/
def learnUntil (now keep : U64) : U64 := core.num.U64.saturating_add now keep

/-- The row `learn` writes for a new triplet at `now`: resolved, no request
owed, the spacing of the requests for the place's address and who made it
kept. -/
def learnedRow (address : U32) (link : Std.Array U8 6#usize) (expiry now : U64) (asked : When)
    (origin : Origin) : Neighbour :=
  { kept := Kept.Resolved, address, link, «until» := expiry, updated := now, sent := 0#u8,
    want := Want.No, asked, origin }

/-- Whether the lock keeps the held row `n` from taking `link` at `now`: the
packet is not an announcement, `link` is another link address, and the row
was updated less than `LOCK_MS` ago (call 7). The test `learn` computes. -/
def learnLocks (announced : Announced) (n : Neighbour) (link : Std.Array U8 6#usize) (now : U64) :
    Bool :=
  ((match announced with | .No => true | .Yes => false) && (n.link.val != link.val)) &&
    decide (now < core.num.U64.saturating_add n.updated LOCK_MS)

/-- What a new triplet keeps of the address's own place: its spacing and who
made it; for an address with no place, none and a peer. -/
inductive LearnBefore (s : Link M A N O N6 R6 Ow) (at_ count : Usize) : When × Origin → Prop
  | own {rows : Slice Neighbour} {n : Neighbour} (inside : at_ < count)
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) :
      LearnBefore s at_ count (n.asked, n.origin)
  | none (outside : ¬ at_ < count) : LearnBefore s at_ count (.Never, .Peer)

/-- The place a new triplet takes: the address's own, else the one
`place_for` gives a peer's packet. -/
inductive LearnPlace (s : Link M A N O N6 R6 Ow) (now : U64) (at_ count : Usize) : Usize → Prop
  | own (has : at_ ≠ count) : LearnPlace s now at_ count at_
  | other {place : Usize} (lacks : at_ = count) (offered : Link.place_for mem s now .Peer = ok place) :
      LearnPlace s now at_ count place

/-- The effect relation of `Link::learn`, one constructor per outcome. -/
inductive LearnRun (s : Link M A N O N6 R6 Ow) (address : U32) (link : Std.Array U8 6#usize)
    (now : U64) (insert : Insert) (announced : Announced) : Bool → Link M A N O N6 R6 Ow → Prop
  /-- An IPv4 group address: not learned. -/
  | group (group : Link.arp_group4 mem s address = ok true) :
      LearnRun s address link now insert announced false s
  /-- The address is held and the lock does not hold: its link address,
  timeout and update time updated. -/
  | merged {count at_ : Usize} {rows : Slice Neighbour} {back : Slice Neighbour → N}
      {n : Neighbour} {put : Neighbour → Slice Neighbour}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok true)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rows, back))
      (write : Slice.index_mut_usize rows at_ = ok (n, put))
      (unlocked : learnLocks announced n link now = false) :
      LearnRun s address link now insert announced true
        { s with
          neighbours := back (put { n with link := link, «until» := learnUntil now s.keep_ms, updated := now }) }
  /-- The address is held and the lock holds: the row written back as it was. -/
  | locked {count at_ : Usize} {rows : Slice Neighbour} {back : Slice Neighbour → N}
      {n : Neighbour} {put : Neighbour → Slice Neighbour}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok true)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rows, back))
      (write : Slice.index_mut_usize rows at_ = ok (n, put))
      (lock : learnLocks announced n link now = true) :
      LearnRun s address link now insert announced true { s with neighbours := back (put n) }
  /-- Not held, and not to be added: nothing. -/
  | refused {count at_ : Usize}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (refuse : insert = .No) :
      LearnRun s address link now insert announced false s
  /-- Not held, to be added, and no place: not kept. -/
  | full {count at_ : Usize} {before : When × Origin}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (add : insert = .Yes)
      (kept : LearnBefore mem s at_ count before)
      (none : LearnPlace mem s now at_ count count) :
      LearnRun s address link now insert announced false s
  /-- Not held, to be added, and a place: the triplet written there. -/
  | added {count at_ at1 : Usize} {before : When × Origin} {rows rows' : Slice Neighbour}
      {back : Slice Neighbour → N}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (add : insert = .Yes)
      (kept : LearnBefore mem s at_ count before)
      (taken : LearnPlace mem s now at_ count at1)
      (room : at1 ≠ count)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rows, back))
      (write : Slice.update rows at1
        (learnedRow address link (learnUntil now s.keep_ms) now before.1 before.2) = ok rows') :
      LearnRun s address link now insert announced false { s with neighbours := back rows' }

private theorem before_of {s : Link M A N O N6 R6 Ow} {at_ count : Usize} {before : When × Origin}
    (h : (if at_ < count then do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let n ← Slice.index_usize rows at_
      ok (n.asked, n.origin)
    else ok (When.Never, Origin.Peer)) = ok before) :
    LearnBefore mem s at_ count before := by
  by_cases inside : at_ < count
  · rw [ite_eq_left inside] at h
    obtain ⟨rows, asRef, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨n, read, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases Result.ok_injective h
    exact .own inside asRef read
  · rw [ite_eq_right inside] at h
    cases Result.ok_injective h
    exact .none inside

private theorem of_before {s : Link M A N O N6 R6 Ow} {at_ count : Usize} {before : When × Origin}
    (h : LearnBefore mem s at_ count before) :
    (if at_ < count then do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let n ← Slice.index_usize rows at_
      ok (n.asked, n.origin)
    else ok (When.Never, Origin.Peer)) = ok before := by
  cases h with
  | own inside asRef read => rw [ite_eq_left inside, asRef, Std.bind_ok, read, Std.bind_ok]
  | none outside => rw [ite_eq_right outside]

private theorem place_of' {s : Link M A N O N6 R6 Ow} {now : U64} {at_ count at1 : Usize}
    (h : (if at_ = count then Link.place_for mem s now .Peer else ok at_) = ok at1) :
    LearnPlace mem s now at_ count at1 := by
  by_cases lacks : at_ = count
  · rw [ite_eq_left lacks] at h
    exact .other lacks h
  · rw [ite_eq_right lacks] at h
    cases Result.ok_injective h
    exact .own lacks

private theorem of_place {s : Link M A N O N6 R6 Ow} {now : U64} {at_ count at1 : Usize}
    (h : LearnPlace mem s now at_ count at1) :
    (if at_ = count then Link.place_for mem s now .Peer else ok at_) = ok at1 := by
  cases h with
  | own has => rw [ite_eq_right has]
  | other lacks offered => rw [ite_eq_left lacks, offered]

private theorem learn_to_run (s : Link M A N O N6 R6 Ow) (address : U32)
    (link : Std.Array U8 6#usize) (now : U64) (insert : Insert) (announced : Announced)
    (merged : Bool) (s' : Link M A N O N6 R6 Ow)
    (h : Link.learn mem s address link now insert announced = ok (merged, s')) :
    LearnRun mem s address link now insert announced merged s' := by
  unfold Link.learn at h
  obtain ⟨isGroup, group, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  cases isGroup with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .group group
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨count, len, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨at_, place, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨isHeld, held, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  cases isHeld with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨⟨rows, back⟩, asMut, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨⟨n, put⟩, write, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    have tail : (if learnLocks announced n link now = true then
          ok (true, { s with neighbours := back (put n) })
        else ok (true, { s with
          neighbours := back (put { n with link := link, «until» := learnUntil now s.keep_ms, updated := now }) })) =
        ok (merged, s') := by
      cases announced <;> simp only [Std.bind_ok, CodecMeaning.byte_array_ne_value] at h <;> exact h
    cases lock : learnLocks announced n link now with
    | true =>
      rw [lock, ite_eq_left rfl] at tail
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      exact .locked group len place held asMut write lock
    | false =>
      rw [lock, ite_eq_right Bool.false_ne_true] at tail
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      exact .merged group len place held asMut write lock
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  cases insert with
  | No =>
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .refused group len place held rfl
  | Yes =>
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨asked, origin⟩, kept, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨at1, taken, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  by_cases none : at1 = count
  · rw [ite_eq_left none] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    subst none
    exact .full group len place held rfl (before_of mem kept) (place_of' mem taken)
  · rw [ite_eq_right none] at h
    obtain ⟨⟨rows, back⟩, asMut, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨rows', write, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .added group len place held rfl (before_of mem kept) (place_of' mem taken) none asMut write

private theorem learn_of_run (s : Link M A N O N6 R6 Ow) (address : U32)
    (link : Std.Array U8 6#usize) (now : U64) (insert : Insert) (announced : Announced)
    (merged : Bool) (s' : Link M A N O N6 R6 Ow)
    (run : LearnRun mem s address link now insert announced merged s') :
    Link.learn mem s address link now insert announced = ok (merged, s') := by
  unfold Link.learn
  cases run with
  | group group => rw [group, Std.bind_ok, ite_eq_left rfl]
  | @merged count at_ rows back n put group len place held asMut write unlocked =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_left rfl]
    refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, write, ?_⟩
    have tail : (if learnLocks announced n link now = true then
          ok (true, { s with neighbours := back (put n) })
        else ok (true, { s with
          neighbours := back (put { n with link := link, «until» := learnUntil now s.keep_ms, updated := now }) })) =
        ok (true, { s with
          neighbours := back (put { n with link := link, «until» := learnUntil now s.keep_ms, updated := now }) }) := by
      rw [unlocked, ite_eq_right Bool.false_ne_true]
    cases announced <;> simp only [Std.bind_ok, CodecMeaning.byte_array_ne_value] <;> exact tail
  | @locked count at_ rows back n put group len place held asMut write lock =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_left rfl]
    refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, write, ?_⟩
    have tail : (if learnLocks announced n link now = true then
          ok (true, { s with neighbours := back (put n) })
        else ok (true, { s with
          neighbours := back (put { n with link := link, «until» := learnUntil now s.keep_ms, updated := now }) })) =
        ok (true, { s with neighbours := back (put n) }) := by
      rw [lock, ite_eq_left rfl]
    cases announced <;> simp only [Std.bind_ok, CodecMeaning.byte_array_ne_value] <;> exact tail
  | refused group len place held refuse =>
    subst refuse
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [↓reduceIte]
  | @full count at_ before group len place held add kept none =>
    obtain ⟨asked, origin⟩ := before
    subst add
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, of_before mem kept, ?_⟩
    simp only [uncurry_apply_pair]
    rw [of_place mem none, Std.bind_ok, ite_eq_left rfl]
  | @added count at_ at1 before rows rows' back group len place held add kept taken room asMut write =>
    obtain ⟨asked, origin⟩ := before
    subst add
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨_, of_before mem kept, ?_⟩
    simp only [uncurry_apply_pair]
    rw [of_place mem taken, Std.bind_ok, ite_eq_right room]
    refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
    exact Library.bind_eq_ok.mpr ⟨_, write, rfl⟩

theorem learn_effect (s : Link M A N O N6 R6 Ow) (address : U32) (link : Std.Array U8 6#usize)
    (now : U64) (insert : Insert) (announced : Announced) (merged : Bool)
    (s' : Link M A N O N6 R6 Ow) :
    Link.learn mem s address link now insert announced = ok (merged, s') ↔
      LearnRun mem s address link now insert announced merged s' :=
  ⟨learn_to_run mem s address link now insert announced merged s',
   learn_of_run mem s address link now insert announced merged s'⟩

/-- `learn` changes only the cache. -/
theorem LearnRun.frame {s s' : Link M A N O N6 R6 Ow} {address : U32} {link : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {announced : Announced} {merged : Bool}
    (run : LearnRun mem s address link now insert announced merged s') :
    s' = { s with neighbours := s'.neighbours } := by
  cases run <;> rfl

end LinkEffect
