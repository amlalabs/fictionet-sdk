import FictionetLayerLink
import Library
import CodecMeaning.Equality
import LinkLayer.Effect.ForgetFailure
import LinkLayer.Effect.RememberNeighbour

/-! # `Link::merge`, the one place proofs read it

`merge` is RFC 826's merge of a sender into the ARP cache at `now`. An IPv4
group address is never learned. When the address is held, its link address
becomes `link` and its timeout restarts (RFC 1122 section 2.3.2.1), the lock
time too when the packet changes something (`heldRow`), unless the lock holds
(`mergeLocks`: not a claim, another link address, less than `LOCK_MS` since
its last change; call 7, rfc/link DEVIATIONS.md), when nothing changes; the answer (the merge
flag) is `true` either way. Otherwise, when `insert`, the triplet
takes the address's own place, keeping its spacing and who made it, or a new
one, this host's when a lookup of the address failed at `now` itself (`answersLate`): for a pair the host is taught (`Insert::Yes`) the one of
`Link::place_to_teach`, for a peer's packet the one of `Link::place_to_add`
(call 6, rfc/link DEVIATIONS.md). With none it is not kept: a peer's packet
never takes this host's place. Kept or not, such a triplet ends the hold after a
failed lookup of its address (`Link::forget_failure`). The answer is then `false`.

`merge_effect` states a run as `MergeRun`. It is the only proof that unfolds
`Link.merge`. `mergeUntil` is the timeout the body computes and
`mergedRow` the row it writes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU)

/-- Until when a link address learned at `now` is kept. -/
def mergeUntil (now keep : U64) : U64 := core.num.U64.saturating_add now keep

/-- Whether what was heard confirms the pair: the program's word, or a reply to this host. -/
def confirms (heard : Heard) : Bool :=
  match heard with
  | .Told | .Answer => true
  | _ => false

/-- Whether what was heard claims the address, as the program's word does: it waits out no lock. -/
def claimsAddress (heard : Heard) : Bool :=
  match heard with
  | .Told | .Claim => true
  | _ => false

/-- Whether the merge starts the lock time of the held row `n`: `link` is another link address, or what was heard confirms
the pair for the first time. -/
def startsLock (n : Neighbour) (link : Std.Array U8 6#usize) (heard : Heard) : Bool :=
  n.link.val != link.val || (confirms heard && !n.confirmed)

/-- The row `merge` writes over the held row `n`. -/
def heldRow (n : Neighbour) (link : Std.Array U8 6#usize) (expiry now : U64) (heard : Heard) : Neighbour :=
  { n with
    link := link, «until» := expiry, updated := now
    changed := if startsLock n link heard then now else n.changed
    confirmed := if startsLock n link heard then confirms heard else n.confirmed }

/-- The row `merge` writes for a new triplet at `now` over `n`: resolved, no
request owed, the spacing of the requests for the place's address and who made
it kept. The place goes on remembering a failure. -/
def mergedRow (n : Neighbour) (address : U32) (link : Std.Array U8 6#usize) (expiry now : U64) (heard : Heard)
    (asked : When) (origin : Origin) : Neighbour :=
  { kept := Kept.Resolved, address, link, «until» := expiry, updated := now, changed := now
    confirmed := confirms heard, sent := 0#u8, want := Want.No, asked, origin, failed := n.failed }

/-- Updated `neighbours_used` after writing slot `at_` with `at_ + 1 = used1`. -/
def grownUsed (cur used1 : Usize) : Usize :=
  if used1 > cur then used1 else cur

/-- Whether the lock keeps the held row `n` from taking `link` at `now`: the
packet is not a claim, `link` is another link address, and the row changed
less than `LOCK_MS` ago (call 7). The test `merge` computes. -/
def mergeLocks (heard : Heard) (n : Neighbour) (link : Std.Array U8 6#usize) (now : U64) :
    Bool :=
  (!claimsAddress heard && (n.link.val != link.val)) &&
    decide (now < core.num.U64.saturating_add n.changed LOCK_MS)

/-- No lock holds against a pair the program gives. -/
theorem told_unlocked (n : Neighbour) (link : Std.Array U8 6#usize) (now : U64) : mergeLocks .Told n link now = false := rfl

/-- Whether a peer's packet answers a lookup of `address` that failed at `now` itself. -/
def answersLate (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (now : U64) : Insert → Result Bool
  | .Peer => Link.just_failed mem s now address
  | _ => ok false

/-- What a new triplet keeps of the address's own place: its spacing and who
made it. For an address with no place, no request went, and a peer made it,
or this host when it is the `late` answer to a lookup. -/
inductive MergeBefore (s : Link M A N O N6 R6 D6 Ow OU) (at_ count : Usize) (late : Bool) : When × Origin → Prop
  | own {rows : Slice Neighbour} {n : Neighbour} (inside : at_ < count)
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok rows)
      (read : Slice.index_usize rows at_ = ok n) :
      MergeBefore s at_ count late (n.asked, n.origin)
  | none (outside : ¬ at_ < count) : MergeBefore s at_ count late (.Never, if late then .Ours else .Peer)

/-- The place a new triplet takes: the address's own, else the one
`place_to_teach` gives a pair the host is taught, or `place_to_add` a peer's
packet. -/
inductive MergePlace (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (now : U64) (insert : Insert) (at_ count : Usize) :
    Usize → Prop
  | own (has : at_ ≠ count) : MergePlace s address now insert at_ count at_
  | peer {place : Usize} (lacks : at_ = count) (untaught : insert ≠ .Yes)
      (offered : Link.place_to_add mem s address now = ok place) : MergePlace s address now insert at_ count place
  | taught {place : Usize} (lacks : at_ = count) (yes : insert = .Yes)
      (offered : Link.place_to_teach mem s now = ok place) : MergePlace s address now insert at_ count place

/-- The effect relation of `Link::merge`, one constructor per outcome. -/
inductive MergeRun (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (link : Std.Array U8 6#usize)
    (now : U64) (insert : Insert) (heard : Heard) : Bool → Link M A N O N6 R6 D6 Ow OU → Prop
  /-- An IPv4 group address: not learned. -/
  | group (group : Link.arp_group4 mem s address = ok true) :
      MergeRun s address link now insert heard false s
  /-- The address is held and the lock does not hold: its row (`heldRow`)
  and the hint updated. -/
  | merged {count at_ : Usize} {read rows : Slice Neighbour} {back : Slice Neighbour → N}
      {row n : Neighbour} {put : Neighbour → Slice Neighbour} {s' : Link M A N O N6 R6 D6 Ow OU}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok true)
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok read)
      (look : Slice.index_usize read at_ = ok row)
      (unlocked : mergeLocks heard row link now = false)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours =
        ok (rows, back))
      (write : Slice.index_mut_usize rows at_ = ok (n, put))
      (remember : Link.remember_neighbour mem
        { s with
          neighbours := back (put (heldRow n link (mergeUntil now s.keep_ms) now heard)) }
        at_ = ok s') :
      MergeRun s address link now insert heard true s'
  /-- The address is held and the lock holds: nothing. -/
  | locked {count at_ : Usize} {read : Slice Neighbour} {row : Neighbour}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok true)
      (asRef : mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours = ok read)
      (look : Slice.index_usize read at_ = ok row)
      (lock : mergeLocks heard row link now = true) :
      MergeRun s address link now insert heard true s
  /-- Not held, and not to be added: nothing. -/
  | refused {count at_ : Usize}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (refuse : insert = .No) :
      MergeRun s address link now insert heard false s
  /-- Not held, to be added, and no place: not kept. The hold after a failed lookup of the address ends. -/
  | full {count at_ : Usize} {late : Bool} {before : When × Origin} {s₁ : Link M A N O N6 R6 D6 Ow OU}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (add : insert ≠ .No)
      (answers : answersLate mem s address now insert = ok late)
      (forget : Link.forget_failure mem s address = ok s₁)
      (kept : MergeBefore mem s₁ at_ count late before)
      (none : MergePlace mem s₁ address now insert at_ count count) :
      MergeRun s address link now insert heard false s₁
  /-- Not held, to be added, and a place: the hold after a failed lookup of the address ended, the triplet
  written there, `neighbours_used` raised if needed, and the hint updated. -/
  | added {count at_ at1 used1 : Usize} {late : Bool} {before : When × Origin} {rows : Slice Neighbour}
      {back : Slice Neighbour → N} {n : Neighbour} {put : Neighbour → Slice Neighbour}
      {s₁ s' : Link M A N O N6 R6 D6 Ow OU}
      (group : Link.arp_group4 mem s address = ok false)
      (len : Link.neighbours_len mem s = ok count)
      (place : Link.place_of mem s address = ok at_)
      (held : Link.held mem s at_ now = ok false)
      (add : insert ≠ .No)
      (answers : answersLate mem s address now insert = ok late)
      (forget : Link.forget_failure mem s address = ok s₁)
      (kept : MergeBefore mem s₁ at_ count late before)
      (taken : MergePlace mem s₁ address now insert at_ count at1)
      (room : at1 ≠ count)
      (nextUsed : at1 + 1#usize = ok used1)
      (asMut : mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s₁.neighbours =
        ok (rows, back))
      (write : Slice.index_mut_usize rows at1 = ok (n, put))
      (remember : Link.remember_neighbour mem
        { s₁ with
          neighbours := back (put (mergedRow n address link (mergeUntil now s.keep_ms) now heard before.1 before.2))
          neighbours_used := grownUsed s₁.neighbours_used used1 }
        at1 = ok s') :
      MergeRun s address link now insert heard false s'

private theorem before_of {s : Link M A N O N6 R6 D6 Ow OU} {at_ count : Usize} {late : Bool}
    {found : Link M A N O N6 R6 D6 Ow OU × When × Origin}
    (h : (if at_ < count then do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let n ← Slice.index_usize rows at_
      ok (s, n.asked, n.origin)
    else do
      let o ← if late then ok Origin.Ours else ok Origin.Peer
      ok (s, When.Never, o)) = ok found) :
    ∃ before, found = (s, before) ∧ MergeBefore mem s at_ count late before := by
  by_cases inside : at_ < count
  · rw [ite_eq_left inside] at h
    obtain ⟨rows, asRef, h⟩ := Library.bind_ok_inv h
    obtain ⟨n, read, h⟩ := Library.bind_ok_inv h
    cases Result.ok_injective h
    exact ⟨_, rfl, .own inside asRef read⟩
  · rw [ite_eq_right inside] at h
    cases late <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at h <;> cases Result.ok_injective h <;> exact ⟨_, rfl, .none inside⟩

private theorem of_before {s : Link M A N O N6 R6 D6 Ow OU} {at_ count : Usize} {late : Bool} {before : When × Origin}
    (h : MergeBefore mem s at_ count late before) :
    (if at_ < count then do
      let rows ← mem.coreconvertAsRefSelf_NeighboursSliceNeighbourInst.as_ref s.neighbours
      let n ← Slice.index_usize rows at_
      ok (s, n.asked, n.origin)
    else do
      let o ← if late then ok Origin.Ours else ok Origin.Peer
      ok (s, When.Never, o)) = ok (s, before) := by
  cases h with
  | own inside asRef read => rw [ite_eq_left inside, asRef, Std.bind_ok, read, Std.bind_ok]
  | none outside => rw [ite_eq_right outside]; cases late <;> simp

/-- The place as `merge` computes it. -/
private abbrev placeTaken (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (now : U64) (insert : Insert) (at_ count : Usize) :
    Result Usize :=
  if at_ = count then
    match insert with
    | .No => Link.place_to_add mem s address now
    | .Peer => Link.place_to_add mem s address now
    | .Yes => Link.place_to_teach mem s now
  else ok at_

private theorem place_of' {s : Link M A N O N6 R6 D6 Ow OU} {address : U32} {now : U64} {insert : Insert} {at_ count at1 : Usize}
    (h : placeTaken mem s address now insert at_ count = ok at1) : MergePlace mem s address now insert at_ count at1 := by
  unfold placeTaken at h
  by_cases lacks : at_ = count
  · rw [ite_eq_left lacks] at h
    cases insert with
    | No | Peer => exact .peer lacks nofun h
    | Yes => exact .taught lacks rfl h
  · rw [ite_eq_right lacks] at h
    cases Result.ok_injective h
    exact .own lacks

private theorem of_place {s : Link M A N O N6 R6 D6 Ow OU} {address : U32} {now : U64} {insert : Insert} {at_ count at1 : Usize}
    (h : MergePlace mem s address now insert at_ count at1) : placeTaken mem s address now insert at_ count = ok at1 := by
  unfold placeTaken
  cases h with
  | own has => rw [ite_eq_right has]
  | peer lacks untaught offered =>
    rw [ite_eq_left lacks]
    cases insert <;> first | exact offered | exact absurd rfl untaught
  | taught lacks yes offered => subst yes; rw [ite_eq_left lacks]; exact offered

private theorem grown_eq (cur used1 : Usize) :
    (if used1 > cur then ok used1 else ok cur : Result Usize) = ok (grownUsed cur used1) := by
  unfold grownUsed
  split <;> rfl

theorem confirms_eq (heard : Heard) : heard.confirms = ok (confirms heard) := by
  cases heard <;> rfl

private theorem claims_eq (heard : Heard) : heard.claims = ok (claimsAddress heard) := by
  cases heard <;> rfl

private theorem starts_eq (n : Neighbour) (link : Std.Array U8 6#usize) (now : U64) (heard : Heard) :
    (if n.link.val != link.val || (confirms heard && ¬ n.confirmed) then ok (now, confirms heard)
      else ok (n.changed, n.confirmed) : Result (U64 × Bool)) =
      ok (if startsLock n link heard then now else n.changed,
        if startsLock n link heard then confirms heard else n.confirmed) := by
  simp only [startsLock, Bool.not_eq_true, Bool.decide_eq_false]
  split <;> simp only [*, ↓reduceIte, Bool.false_eq_true]

private theorem merge_to_run (s : Link M A N O N6 R6 D6 Ow OU) (address : U32)
    (link : Std.Array U8 6#usize) (now : U64) (insert : Insert) (heard : Heard)
    (merged : Bool) (s' : Link M A N O N6 R6 D6 Ow OU)
    (h : Link.merge mem s address link now insert heard = ok (merged, s')) :
    MergeRun mem s address link now insert heard merged s' := by
  unfold Link.merge at h
  obtain ⟨isGroup, group, h⟩ := Library.bind_ok_inv h
  cases isGroup with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .group group
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  simp only [lift, confirms_eq, Std.bind_ok] at h
  obtain ⟨count, len, h⟩ := Library.bind_ok_inv h
  obtain ⟨at_, place, h⟩ := Library.bind_ok_inv h
  obtain ⟨isHeld, held, h⟩ := Library.bind_ok_inv h
  cases isHeld with
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨read, asRef, h⟩ := Library.bind_ok_inv h
    obtain ⟨row, look, h⟩ := Library.bind_ok_inv h
    have tail : (if mergeLocks heard row link now = true then ok (true, s) else do
          let (rows, back) ← mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
          let (n, put) ← Slice.index_mut_usize rows at_
          let self1 ← Link.remember_neighbour mem
            { s with
              neighbours := back (put (heldRow n link (mergeUntil now s.keep_ms) now heard)) }
            at_
          ok (true, self1)) = ok (merged, s') := by
      simp only [Std.bind_ok, CodecMeaning.byte_array_ne_value, claims_eq, starts_eq] at h
      exact h
    cases lock : mergeLocks heard row link now with
    | true =>
      rw [lock, ite_eq_left rfl] at tail
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      exact .locked group len place held asRef look lock
    | false =>
      rw [lock, ite_eq_right Bool.false_ne_true] at tail
      obtain ⟨⟨rows, back⟩, asMut, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨⟨n, put⟩, write, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨self1, rem, tail⟩ := Library.bind_ok_inv tail
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective tail)
      exact .merged group len place held asRef look lock asMut write rem
  | false =>
  rw [ite_eq_right Bool.false_ne_true] at h
  by_cases refuse : insert = .No
  · subst refuse
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .refused group len place held rfl
  obtain ⟨no, adds, h⟩ := Library.bind_ok_inv h
  obtain rfl : no = false := by cases insert <;> first | exact absurd rfl refuse | exact (Result.ok_injective adds).symm
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, peer, h⟩ := Library.bind_ok_inv h
  obtain ⟨late, answers, h⟩ := Library.bind_ok_inv h
  replace answers : answersLate mem s address now insert = ok late := by
    cases insert <;> cases Result.ok_injective peer <;> exact answers
  obtain ⟨s₁, forget, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, reads, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨asked, origin⟩, rfl, kept⟩ := before_of mem reads
  obtain ⟨at1, taken, h⟩ := Library.bind_ok_inv h
  by_cases none : at1 = count
  · rw [ite_eq_left none] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    subst none
    exact .full group len place held refuse answers forget kept (place_of' mem taken)
  · rw [ite_eq_right none] at h
    obtain ⟨used1, nextUsed, h⟩ := Library.bind_ok_inv h
    rw [grown_eq, Std.bind_ok] at h
    obtain ⟨⟨rows, back⟩, asMut, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨n, put⟩, write, h⟩ := Library.bind_ok_inv h
    obtain ⟨self1, rem, h⟩ := Library.bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact .added group len place held refuse answers forget kept (place_of' mem taken) none nextUsed
      asMut write rem

private theorem merge_of_run (s : Link M A N O N6 R6 D6 Ow OU) (address : U32)
    (link : Std.Array U8 6#usize) (now : U64) (insert : Insert) (heard : Heard)
    (merged : Bool) (s' : Link M A N O N6 R6 D6 Ow OU)
    (run : MergeRun mem s address link now insert heard merged s') :
    Link.merge mem s address link now insert heard = ok (merged, s') := by
  unfold Link.merge
  cases run with
  | group group => rw [group, Std.bind_ok, ite_eq_left rfl]
  | @merged _ at_ _ _ _ row _ _ _ group len place held asRef look unlocked asMut write rem =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, confirms_eq, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_left rfl]
    refine Library.bind_eq_ok.mpr ⟨_, asRef, Library.bind_eq_ok.mpr ⟨_, look, ?_⟩⟩
    have tail : (if mergeLocks heard row link now = true then ok (true, s) else do
          let (rows, back) ← mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
          let (n, put) ← Slice.index_mut_usize rows at_
          let self1 ← Link.remember_neighbour mem
            { s with
              neighbours := back (put (heldRow n link (mergeUntil now s.keep_ms) now heard)) }
            at_
          ok (true, self1)) = ok (true, s') := by
      rw [unlocked, ite_eq_right Bool.false_ne_true]
      exact Library.bind_eq_ok.mpr ⟨_, asMut, Library.bind_eq_ok.mpr ⟨_, write, Library.bind_eq_ok.mpr ⟨_, rem, rfl⟩⟩⟩
    simp only [Std.bind_ok, CodecMeaning.byte_array_ne_value, claims_eq, starts_eq]
    exact tail
  | @locked _ at_ _ row group len place held asRef look lock =>
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, confirms_eq, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_left rfl]
    refine Library.bind_eq_ok.mpr ⟨_, asRef, Library.bind_eq_ok.mpr ⟨_, look, ?_⟩⟩
    have tail : (if mergeLocks heard row link now = true then ok (true, s) else do
          let (rows, back) ← mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut s.neighbours
          let (n, put) ← Slice.index_mut_usize rows at_
          let self1 ← Link.remember_neighbour mem
            { s with
              neighbours := back (put (heldRow n link (mergeUntil now s.keep_ms) now heard)) }
            at_
          ok (true, self1)) = ok (true, s) := by
      rw [lock, ite_eq_left rfl]
    simp only [Std.bind_ok, CodecMeaning.byte_array_ne_value, claims_eq, starts_eq]
    exact tail
  | refused group len place held refuse =>
    subst refuse
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, confirms_eq, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [↓reduceIte]
  | @full count at_ late before s₁ group len place held add answers forget kept none =>
    obtain ⟨asked, origin⟩ := before
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, confirms_eq, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    refine Library.bind_eq_ok.mpr ⟨false, by cases insert <;> first | exact absurd rfl add | rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨insert matches .Peer, by cases insert <;> rfl,
      Library.bind_eq_ok.mpr ⟨late, by cases insert <;> exact answers, ?_⟩⟩
    refine Library.bind_eq_ok.mpr ⟨_, forget, Library.bind_eq_ok.mpr ⟨_, of_before mem kept, ?_⟩⟩
    simp only [uncurry_apply_pair]
    refine Library.bind_eq_ok.mpr ⟨_, of_place mem none, ?_⟩
    rw [ite_eq_left rfl]
  | @added count at_ at1 used1 late before rows back n put s₁ s' group len place held add answers forget kept taken room nextUsed asMut write rem =>
    obtain ⟨asked, origin⟩ := before
    rw [group, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    simp only [lift, confirms_eq, Std.bind_ok]
    rw [len, Std.bind_ok, place, Std.bind_ok, held, Std.bind_ok, ite_eq_right Bool.false_ne_true]
    refine Library.bind_eq_ok.mpr ⟨false, by cases insert <;> first | exact absurd rfl add | rfl, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Library.bind_eq_ok.mpr ⟨insert matches .Peer, by cases insert <;> rfl,
      Library.bind_eq_ok.mpr ⟨late, by cases insert <;> exact answers, ?_⟩⟩
    refine Library.bind_eq_ok.mpr ⟨_, forget, Library.bind_eq_ok.mpr ⟨_, of_before mem kept, ?_⟩⟩
    simp only [uncurry_apply_pair]
    refine Library.bind_eq_ok.mpr ⟨_, of_place mem taken, ?_⟩
    rw [ite_eq_right room, nextUsed, Std.bind_ok, grown_eq, Std.bind_ok]
    refine Library.bind_eq_ok.mpr ⟨_, asMut, ?_⟩
    refine Library.bind_eq_ok.mpr ⟨_, write, ?_⟩
    exact Library.bind_eq_ok.mpr ⟨_, rem, rfl⟩

theorem merge_effect (s : Link M A N O N6 R6 D6 Ow OU) (address : U32) (link : Std.Array U8 6#usize)
    (now : U64) (insert : Insert) (heard : Heard) (merged : Bool)
    (s' : Link M A N O N6 R6 D6 Ow OU) :
    Link.merge mem s address link now insert heard = ok (merged, s') ↔
      MergeRun mem s address link now insert heard merged s' :=
  ⟨merge_to_run mem s address link now insert heard merged s',
   merge_of_run mem s address link now insert heard merged s'⟩

/-- `merge` changes only the ARP cache, its usage and hint metadata, and when its next work is due. -/
theorem MergeRun.frame {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U32} {link : Std.Array U8 6#usize}
    {now : U64} {insert : Insert} {heard : Heard} {merged : Bool}
    (run : MergeRun mem s address link now insert heard merged s') :
    s' = { s with
      neighbours := s'.neighbours
      neighbours_used := s'.neighbours_used
      neighbour_hint := s'.neighbour_hint
      arp_due := s'.arp_due } := by
  cases run with
  | merged _ _ _ _ _ _ _ _ _ rem => rw [((remember_neighbour_effect mem _ _ _).mp rem).frame]
  | full _ _ _ _ _ _ forget _ _ => rw [((forget_failure_effect mem _ _ _).mp forget).frame]
  | added _ _ _ _ _ _ forget _ _ _ _ _ _ rem =>
    rw [((remember_neighbour_effect mem _ _ _).mp rem).frame, ((forget_failure_effect mem _ _ _).mp forget).frame]
  | _ => rfl

end LinkEffect
