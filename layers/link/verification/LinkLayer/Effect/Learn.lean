import ReceiveBufferProofs
import LinkLayer.Effect.Unheld
import Library

/-! # `Link::learn`, the one place proofs read it

`learn` is RFC 826's merge of a sender into the ARP cache at `now`. An IPv4
group address is never learned. When the address is held, its link address
becomes `link` and its timeout restarts (RFC 1122 section 2.3.2.1); the
answer (the merge flag) is `true`. Otherwise, when `insert`, the triplet
takes the address's own place or a free one (`Link::free_place`); with no
place free it is not kept, and the period no request goes in starts
(`Link::unheld`). A time so late that the timeout saturates starts that
period too. The answer is then `false`.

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

/-- The row `learn` writes for a new triplet: resolved, no request owed,
the spacing of the requests for the place's address kept. -/
def learnedRow (address : U32) (link : Std.Array U8 6#usize) (expiry : U64) (asked : When) :
    Neighbour :=
  { kept := Kept.Resolved, address, link, «until» := expiry, sent := 0#u8, want := Want.No, asked }

/-- The end of `learn` after a row is written into `t`: past
`u64::MAX - keep_ms` the period no request goes in starts. -/
inductive LearnLate (now : U64) (t : Link M A N O N6 R6 Ow) : Link M A N O N6 R6 Ow → Prop
  | late {lim : U64} {s' : Link M A N O N6 R6 Ow}
      (limit : core.num.U64.MAX - t.keep_ms = ok lim) (past : now > lim)
      (unheld : Link.unheld mem t now = ok s') :
      LearnLate now t s'
  | early {lim : U64}
      (limit : core.num.U64.MAX - t.keep_ms = ok lim) (within : ¬ now > lim) :
      LearnLate now t t

/-- The spacing a new triplet keeps: the place's own when the address has
one, else none. -/
inductive LearnAsked (s : Link M A N O N6 R6 Ow) (at_ count : Usize) : When → Prop
  | own {rows : Slice Neighbour} {n : Neighbour} (inside : at_ < count)
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) :
      LearnAsked s at_ count n.asked
  | none (outside : ¬ at_ < count) : LearnAsked s at_ count .Never

/-- The place a new triplet takes: the address's own, else a free one. -/
inductive LearnPlace (s : Link M A N O N6 R6 Ow) (now : U64) (at_ count : Usize) : Usize → Prop
  | own (has : at_ ≠ count) : LearnPlace s now at_ count at_
  | free {place : Usize} (lacks : at_ = count) (free : Link.free_place mem s now = ok place) :
      LearnPlace s now at_ count place

/-- The effect relation of `Link::learn`, one constructor per outcome. -/
inductive LearnRun (s : Link M A N O N6 R6 Ow) (address : U32) (link : Std.Array U8 6#usize)
    (now : U64) (insert : Insert) : Bool → Link M A N O N6 R6 Ow → Prop
  /-- An IPv4 group address: not learned. -/
  | group (group : Link.arp_group4 mem s address = ok true) :
      LearnRun s address link now insert false s
  /-- The address is held: its link address and timeout updated. -/
  | merged {count at_ : Usize} {rows : Slice Neighbour} {back : Slice Neighbour → N}
      {n : Neighbour} {put : Neighbour → Slice Neighbour} {s' : Link M A N O N6 R6 Ow}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok true)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rows, back))
      (write : Slice.index_mut_usize rows at_ = ok (n, put))
      (late : LearnLate mem now
        { s with neighbours := back (put { n with link, «until» := learnUntil now s.keep_ms }) } s') :
      LearnRun s address link now insert true s'
  /-- Not held, and not to be added: nothing. -/
  | refused {count at_ : Usize}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (refuse : insert = .No) :
      LearnRun s address link now insert false s
  /-- Not held, to be added, and no place: not kept, and the period no
  request goes in starts. -/
  | full {count at_ : Usize} {asked : When} {s' : Link M A N O N6 R6 Ow}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (add : insert = .Yes)
      (spacing : LearnAsked mem s at_ count asked)
      (none : LearnPlace mem s now at_ count count)
      (unheld : Link.unheld mem s now = ok s') :
      LearnRun s address link now insert false s'
  /-- Not held, to be added, and a place: the triplet written there. -/
  | added {count at_ at1 : Usize} {asked : When} {rows : Slice Neighbour}
      {back : Slice Neighbour → N} {old : Neighbour} {put : Neighbour → Slice Neighbour}
      {s' : Link M A N O N6 R6 Ow}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (add : insert = .Yes)
      (spacing : LearnAsked mem s at_ count asked)
      (taken : LearnPlace mem s now at_ count at1)
      (room : at1 ≠ count)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rows, back))
      (write : Slice.index_mut_usize rows at1 = ok (old, put))
      (late : LearnLate mem now
        { s with neighbours := back (put (learnedRow address link (learnUntil now s.keep_ms) asked)) }
        s') :
      LearnRun s address link now insert false s'

private theorem late_of {t s' : Link M A N O N6 R6 Ow} {now : U64} {held : Bool}
    (h : (do
      let i ← core.num.U64.MAX - t.keep_ms
      if now > i then do
        let self1 ← Link.unheld mem t now
        ok (held, self1)
      else ok (held, t)) = ok (held, s')) :
    LearnLate mem now t s' := by
  obtain ⟨lim, limit, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  by_cases past : now > lim
  · rw [ite_eq_left past] at h
    obtain ⟨s1, unheld, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .late limit past unheld
  · rw [ite_eq_right past] at h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .early limit past

private theorem of_late {t s' : Link M A N O N6 R6 Ow} {now : U64} {held : Bool}
    (h : LearnLate mem now t s') :
    (do
      let i ← core.num.U64.MAX - t.keep_ms
      if now > i then do
        let self1 ← Link.unheld mem t now
        ok (held, self1)
      else ok (held, t)) = ok (held, s') := by
  cases h with
  | late limit past unheld => rw [limit, Std.bind_ok, ite_eq_left past, unheld, Std.bind_ok]
  | early limit within => rw [limit, Std.bind_ok, ite_eq_right within]

private theorem asked_of {s : Link M A N O N6 R6 Ow} {at_ count : Usize} {asked : When}
    (h : (if at_ < count then do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let n ← Slice.index_usize rows at_
      ok n.asked
    else ok When.Never) = ok asked) :
    LearnAsked mem s at_ count asked := by
  by_cases inside : at_ < count
  · rw [ite_eq_left inside] at h
    obtain ⟨rows, asRef, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨n, read, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    cases Result.ok_injective h
    exact .own inside asRef read
  · rw [ite_eq_right inside] at h
    cases Result.ok_injective h
    exact .none inside

private theorem of_asked {s : Link M A N O N6 R6 Ow} {at_ count : Usize} {asked : When}
    (h : LearnAsked mem s at_ count asked) :
    (if at_ < count then do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let n ← Slice.index_usize rows at_
      ok n.asked
    else ok When.Never) = ok asked := by
  cases h with
  | own inside asRef read => rw [ite_eq_left inside, asRef, Std.bind_ok, read, Std.bind_ok]
  | none outside => rw [ite_eq_right outside]

private theorem place_of' {s : Link M A N O N6 R6 Ow} {now : U64} {at_ count at1 : Usize}
    (h : (if at_ = count then Link.free_place mem s now else ok at_) = ok at1) :
    LearnPlace mem s now at_ count at1 := by
  by_cases lacks : at_ = count
  · rw [ite_eq_left lacks] at h
    exact .free lacks h
  · rw [ite_eq_right lacks] at h
    cases Result.ok_injective h
    exact .own lacks

private theorem of_place {s : Link M A N O N6 R6 Ow} {now : U64} {at_ count at1 : Usize}
    (h : LearnPlace mem s now at_ count at1) :
    (if at_ = count then Link.free_place mem s now else ok at_) = ok at1 := by
  cases h with
  | own has => rw [ite_eq_right has]
  | free lacks free => rw [ite_eq_left lacks, free]

private theorem learn_to_run (s : Link M A N O N6 R6 Ow) (address : U32)
    (link : Std.Array U8 6#usize) (now : U64) (insert : Insert) (merged : Bool)
    (s' : Link M A N O N6 R6 Ow) (h : Link.learn mem s address link now insert = ok (merged, s')) :
    LearnRun mem s address link now insert merged s' := by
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
    have tail := late_of mem (held := true) (now := now) (s' := s')
      (t := { s with neighbours := back (put { n with link, «until» := learnUntil now s.keep_ms }) })
    have merged_true : merged = true := by
      obtain ⟨lim, -, h'⟩ := ReceiveBufferProofs.bind_ok_inv h
      split at h'
      · obtain ⟨_, -, h''⟩ := ReceiveBufferProofs.bind_ok_inv h'
        obtain ⟨answered, -⟩ := Prod.mk.inj (Result.ok_injective h'')
        exact answered.symm
      · obtain ⟨answered, -⟩ := Prod.mk.inj (Result.ok_injective h')
        exact answered.symm
    subst merged_true
    exact .merged group len place held asMut write (tail h)
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  cases insert with
  | No =>
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .refused group len place held rfl
  | Yes =>
  simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨asked, spacing, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  obtain ⟨at1, taken, h⟩ := ReceiveBufferProofs.bind_ok_inv h
  by_cases none : at1 = count
  · rw [ite_eq_left none] at h
    obtain ⟨s1, unheld, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    subst none
    exact .full group len place held rfl (asked_of mem spacing) (place_of' mem taken) unheld
  · rw [ite_eq_right none] at h
    obtain ⟨⟨rows, back⟩, asMut, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    obtain ⟨⟨old, put⟩, write, h⟩ := ReceiveBufferProofs.bind_ok_inv h
    have merged_false : merged = false := by
      obtain ⟨lim, -, h'⟩ := ReceiveBufferProofs.bind_ok_inv h
      split at h'
      · obtain ⟨_, -, h''⟩ := ReceiveBufferProofs.bind_ok_inv h'
        obtain ⟨answered, -⟩ := Prod.mk.inj (Result.ok_injective h'')
        exact answered.symm
      · obtain ⟨answered, -⟩ := Prod.mk.inj (Result.ok_injective h')
        exact answered.symm
    subst merged_false
    exact .added group len place held rfl (asked_of mem spacing) (place_of' mem taken) none asMut
      write (late_of mem h)

private theorem learn_of_run (s : Link M A N O N6 R6 Ow) (address : U32)
    (link : Std.Array U8 6#usize) (now : U64) (insert : Insert) (merged : Bool)
    (s' : Link M A N O N6 R6 Ow) (run : LearnRun mem s address link now insert merged s') :
    Link.learn mem s address link now insert = ok (merged, s') := by
  unfold Link.learn
  cases run with
  | group group => rw [group, Std.bind_ok, ite_eq_left rfl]
  | merged group len place held asMut write late =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_left rfl]
    refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, write, ?_⟩
    exact of_late mem late
  | refused group len place held refuse =>
    subst refuse
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [↓reduceIte]
  | full group len place held add spacing none unheld =>
    subst add
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [of_asked mem spacing, Std.bind_ok,
      of_place mem none, Std.bind_ok, ite_eq_left rfl, unheld, Std.bind_ok]
  | added group len place held add spacing taken room asMut write late =>
    subst add
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [of_asked mem spacing, Std.bind_ok,
      of_place mem taken, Std.bind_ok, ite_eq_right room]
    refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, write, ?_⟩
    exact of_late mem late

theorem learn_effect (s : Link M A N O N6 R6 Ow) (address : U32) (link : Std.Array U8 6#usize)
    (now : U64) (insert : Insert) (merged : Bool) (s' : Link M A N O N6 R6 Ow) :
    Link.learn mem s address link now insert = ok (merged, s') ↔
      LearnRun mem s address link now insert merged s' :=
  ⟨learn_to_run mem s address link now insert merged s',
   learn_of_run mem s address link now insert merged s'⟩

/-- `learn` changes only the cache and `unheld_since`. -/
theorem LearnRun.frame {s s' : Link M A N O N6 R6 Ow} {address : U32} {link : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {merged : Bool}
    (run : LearnRun mem s address link now insert merged s') :
    s' = { s with neighbours := s'.neighbours, unheld_since := s'.unheld_since } := by
  cases run with
  | group _ => rfl
  | merged _ _ _ _ _ _ late =>
    cases late with
    | late _ _ unheld =>
      rw [unheld_eq] at unheld
      cases Result.ok_injective unheld
      rfl
    | early _ _ => rfl
  | refused _ _ _ _ _ => rfl
  | full _ _ _ _ _ _ _ unheld =>
    rw [unheld_eq] at unheld
    cases Result.ok_injective unheld
    rfl
  | added _ _ _ _ _ _ _ _ _ _ late =>
    cases late with
    | late _ _ unheld =>
      rw [unheld_eq] at unheld
      cases Result.ok_injective unheld
      rfl
    | early _ _ => rfl

end LinkEffect
