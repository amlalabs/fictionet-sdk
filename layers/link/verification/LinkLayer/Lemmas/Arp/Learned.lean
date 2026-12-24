import LinkLayer.Lemmas.Arp.Table
import LinkLayer.Lemmas.Arp.Teach

/-! # Each outcome of `Link::learn` for a pair the user teaches

At any clock, the ignored pairs included. On a ready table the call returns. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

/-- `out` is `l` with `row` at place `i`, the hint on it, and the used prefix past it. -/
structure NeighbourWritten (l : ArrayLink) (i : Usize) (row : Neighbour) (out : ArrayLink) :
    Prop where
  place : i.val < 8
  rows : out.neighbours.val = l.neighbours.val.set i.val row
  hint : out.neighbour_hint = hintOf i row
  used : out.neighbours_used.val = max l.neighbours_used.val (i.val + 1)
  kept : out = { l with
    neighbours := out.neighbours
    neighbours_used := out.neighbours_used
    neighbour_hint := out.neighbour_hint }

/-- What learning `address` at `mac` does to the link at `now`. -/
inductive NeighbourLearned (l : ArrayLink) (now : U64) (address : U32)
    (mac : Std.Array U8 6#usize) : ArrayLink → Prop
  /-- A multicast or broadcast address is ignored. -/
  | group (isGroup : Link.arp_group4 Mem l address = ok true) : NeighbourLearned l now address mac l
  /-- Another address updated less than a second ago stays. -/
  | locked {i : Usize} {row : Neighbour} (ordinary : Link.arp_group4 Mem l address = ok false)
      (at_ : l.neighbours.val[i.val]? = some row) (resolved : row.kept = .Resolved)
      (named : row.address = address) (live : now.val < row.until.val)
      (locks : learnLocks .No row mac now = true) : NeighbourLearned l now address mac l
  /-- A live row takes the new address and a new expiry. -/
  | merged {i : Usize} {row : Neighbour} {out : ArrayLink}
      (ordinary : Link.arp_group4 Mem l address = ok false)
      (at_ : l.neighbours.val[i.val]? = some row) (resolved : row.kept = .Resolved)
      (named : row.address = address) (live : now.val < row.until.val)
      (unlocked : learnLocks .No row mac now = false)
      (written : NeighbourWritten l i
        { row with link := mac, «until» := learnUntil now l.keep_ms, updated := now } out) :
      NeighbourLearned l now address mac out
  /-- No row has the address and none may be given up: ignored. -/
  | full (ordinary : Link.arp_group4 Mem l address = ok false)
      (unknown : ∀ n ∈ l.neighbours.val, n.kept ≠ .Empty → n.address ≠ address)
      (noPlace : Link.place_to_teach Mem l now = ok 8#usize) : NeighbourLearned l now address mac l
  /-- The address's own row, unresolved or past its time, is written anew. -/
  | renewed {i : Usize} {row : Neighbour} {out : ArrayLink}
      (ordinary : Link.arp_group4 Mem l address = ok false)
      (at_ : l.neighbours.val[i.val]? = some row) (kept : row.kept ≠ .Empty)
      (named : row.address = address) (stale : ¬ (row.kept = .Resolved ∧ now.val < row.until.val))
      (written : NeighbourWritten l i
        (learnedRow address mac (learnUntil now l.keep_ms) now row.asked row.origin) out) :
      NeighbourLearned l now address mac out
  /-- A new address takes the place `place_to_teach` answers. -/
  | added {i : Usize} {out : ArrayLink} (ordinary : Link.arp_group4 Mem l address = ok false)
      (unknown : ∀ n ∈ l.neighbours.val, n.kept ≠ .Empty → n.address ≠ address)
      (chosen : Link.place_to_teach Mem l now = ok i)
      (written : NeighbourWritten l i
        (learnedRow address mac (learnUntil now l.keep_ms) now .Never .Peer) out) :
      NeighbourLearned l now address mac out

/-- Writing a row and remembering it gives `NeighbourWritten`. -/
private theorem written_of_remember {l rowed out : ArrayLink} {i : Usize} {row : Neighbour}
    (place : i.val < 8) (rows : rowed.neighbours.val = l.neighbours.val.set i.val row)
    (used : rowed.neighbours_used.val = max l.neighbours_used.val (i.val + 1))
    (kept : rowed = { l with neighbours := rowed.neighbours, neighbours_used := rowed.neighbours_used })
    (remember : Link.remember_neighbour Mem rowed i = ok out) : NeighbourWritten l i row out := by
  cases (remember_neighbour_effect Mem rowed out i).mp remember with
  | @ok slice n asRef read =>
    rw [mem_nb_ref, ok.injEq] at asRef
    subst asRef
    have found := (LinkLayerResCap.slice_index_ok_bounds rowed.neighbours i n read).2
    rw [rows, List.getElem?_set_self (by rw [nb_len_8]; exact place)] at found
    cases found
    refine ⟨place, rows, rfl, used, ?_⟩
    dsimp only
    rw [kept]

private theorem table_tail {l : ArrayLink} (ready : LinkCoherent l ∧ Distinct l) :
    ∀ j, l.neighbours_used.val ≤ j → j < 8 → ∀ n, l.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.until = 0#u64 := fun j low high n at_ =>
  ready.1.tail_empty j low (by rw [slice_len_8]; exact high) n
    (by rw [slice_getElem_eq_array]; exact at_)

/-- `Link.learn` in the form the public call makes it, at any clock, is one of the outcomes. -/
theorem neighbourLearned_of_run {l out : ArrayLink} {now : U64} {address : U32}
    {mac : Std.Array U8 6#usize} {merged : Bool} (ready : LinkCoherent l ∧ Distinct l)
    (ran : Link.learn Mem l address mac now .Yes .No = ok (merged, out)) :
    NeighbourLearned l now address mac out := by
  obtain ⟨found, foundAt⟩ := neighbour_place ready address
  have tail := table_tail ready
  have live : ∀ {i : Usize} {b : Bool}, Link.place_of Mem l address = ok i →
      Link.held Mem l i now = ok b → i = found ∧ (b = true → ∃ n, l.neighbours.val[i.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = address ∧ now.val < n.until.val) ∧
        (b = false → ∀ n, l.neighbours.val[i.val]? = some n →
          ¬ (n.kept = .Resolved ∧ now.val < n.until.val)) := by
    intro i b place held
    cases Result.ok_injective (place.symm.trans foundAt.run)
    rw [held_eq_spec] at held
    refine ⟨rfl, ?_, ?_⟩
    · rintro rfl
      cases at_ : l.neighbours.val[found.val]? with
      | none => rw [at_] at held; cases Library.ok_inj held
      | some n =>
        rw [at_, ok.injEq, decide_eq_true_eq] at held
        have inside : found.val < 8 := by
          have := (List.getElem?_eq_some_iff.mp at_).1
          rwa [nb_len_8] at this
        obtain ⟨m, same, -, named⟩ := foundAt.found inside
        cases at_.symm.trans same
        exact ⟨n, rfl, held.1, named, held.2⟩
    · rintro rfl n at_
      rw [at_, ok.injEq, decide_eq_false_iff_not] at held
      exact held
  cases (learn_effect Mem l address mac now .Yes .No merged out).mp ran with
  | group isGroup => exact .group isGroup
  | refused _ _ _ _ refuse => cases refuse
  | @locked count i rows back n put ordinary len place held asMut write lock =>
    obtain ⟨-, isLive, -⟩ := live place held
    obtain ⟨m, at_, resolved, named, until_⟩ := isLive rfl
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, at', written⟩ :=
      LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours i n put write
    obtain rfl : m = n := Option.some.inj (at_.symm.trans at')
    have same : arrayMutBack l.neighbours (put m) = l.neighbours := by
      apply Std.Array.ext
      rw [written m]
      apply List.ext_getElem?
      intro j
      by_cases eq : i.val = j
      · subst eq; rw [List.getElem?_set_self inside, at_]
      · rw [List.getElem?_set_ne eq]
    rw [same]
    exact .locked ordinary at_ resolved named until_ lock
  | @merged count i rows back n put _ ordinary len place held asMut write unlocked remember =>
    obtain ⟨-, isLive, -⟩ := live place held
    obtain ⟨m, at_, resolved, named, until_⟩ := isLive rfl
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, at', written⟩ :=
      LinkLayerResCap.slice_index_mut_ok_bounds l.neighbours i n put write
    obtain rfl : m = n := Option.some.inj (at_.symm.trans at')
    rw [nb_len_8] at inside
    have below : i.val < l.neighbours_used.val := by
      by_contra past
      have empty := (tail i.val (by omega) inside m at_).1
      rw [resolved] at empty; cases empty
    exact .merged ordinary at_ resolved named until_ unlocked
      (written_of_remember inside (written _) (by dsimp only; omega) rfl remember)
  | @full count i before ordinary len place held _ kept noPlace =>
    cases Result.ok_injective (len.symm.trans (neighbours_len_eq l))
    cases Result.ok_injective (place.symm.trans foundAt.run)
    cases noPlace with
    | own has => exact absurd rfl has
    | peer _ untaught _ => exact absurd rfl untaught
    | taught lacks _ none =>
      subst lacks
      refine .full ordinary ?_ none
      intro n mem
      obtain ⟨j, high, rfl⟩ := List.getElem_of_mem mem
      exact foundAt.none_before j (by rw [nb_len_8] at high; exact high) _
        (List.getElem?_eq_getElem high)
  | @added count i at1 used1 before rows rows' back _ ordinary len place held _ kept taken room nextUsed asMut write remember =>
    cases Result.ok_injective (len.symm.trans (neighbours_len_eq l))
    obtain ⟨same, -, stale⟩ := live place held
    subst same
    rw [mem_nb_mut, array_as_mut_eq, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨inside, written⟩ := LinkLayerResCap.slice_update_ok_bounds l.neighbours at1 _ rows' write
    rw [nb_len_8] at inside
    obtain ⟨next, nextRun, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
    cases Result.ok_injective (nextUsed.symm.trans nextRun)
    have one : (1#usize : Usize).val = 1 := rfl
    have grown : (grownUsed l.neighbours_used used1).val = max l.neighbours_used.val (at1.val + 1) := by
      unfold grownUsed
      split
      · rename_i more; have : l.neighbours_used.val < used1.val := more; omega
      · rename_i less; have : ¬ l.neighbours_used.val < used1.val := less; omega
    have row := written_of_remember (l := l) inside written grown rfl remember
    cases taken with
    | own has =>
      have low : i.val < 8 := inside
      obtain ⟨n, at_, some_, named⟩ := foundAt.found low
      cases kept with
      | none outside => exact absurd (show i < 8#usize from low) outside
      | @own rows n' _ asRef read =>
        rw [mem_nb_ref, ok.injEq] at asRef
        subst asRef
        obtain rfl : n' = n := Option.some.inj
          ((LinkLayerResCap.slice_index_ok_bounds l.neighbours i n' read).2.symm.trans at_)
        exact .renewed ordinary at_ some_ named (stale rfl _ at_) row
    | peer _ untaught _ => exact absurd rfl untaught
    | taught lacks _ given =>
      subst lacks
      have unknown : ∀ n ∈ l.neighbours.val, n.kept ≠ .Empty → n.address ≠ address := by
        intro n mem
        obtain ⟨j, high, rfl⟩ := List.getElem_of_mem mem
        exact foundAt.none_before j (by rw [nb_len_8] at high; exact high) _
          (List.getElem?_eq_getElem high)
      cases kept with
      | own inside' _ _ => exact absurd (show (8#usize : Usize).val < 8 from inside') (by decide)
      | none _ => exact .added ordinary unknown given row

private theorem remember_returns (l : ArrayLink) (i : Usize) (low : i.val < 8) :
    ∃ out, Link.remember_neighbour Mem l i = ok out := by
  obtain ⟨n, read, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec l.neighbours.to_slice i
      (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; exact low))
  exact ⟨_, (remember_neighbour_effect Mem l _ i).mpr (.ok (mem_nb_ref l.neighbours) read)⟩

/-- `Link.learn` returns at every ready table. -/
theorem neighbour_learn_returns {l : ArrayLink} (ready : LinkCoherent l ∧ Distinct l) (now : U64)
    (address : U32) (mac : Std.Array U8 6#usize) :
    ∃ merged out, Link.learn Mem l address mac now .Yes .No = ok (merged, out) := by
  obtain ⟨isGroup, group, _⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec Mem l l.ipv4_broadcasts.to_slice rfl address)
  cases isGroup with
  | true => exact ⟨_, _, (learn_effect Mem l address mac now .Yes .No _ _).mpr (.group group)⟩
  | false =>
  obtain ⟨found, foundAt⟩ := neighbour_place ready address
  have len := neighbours_len_eq l
  have asMut : Mem.coreconvertAsMutSelf_NeighboursSliceNeighbourInst.as_mut l.neighbours =
      ok (l.neighbours.to_slice, arrayMutBack l.neighbours) := by
    rw [mem_nb_mut, array_as_mut_eq]
  have length : l.neighbours.to_slice.length = 8 := slice_len_8 l
  obtain ⟨isHeld, held⟩ : ∃ b, Link.held Mem l found now = ok b := ⟨_, held_eq_spec l found now⟩
  have write : ∀ (at1 : Usize) (before : When × Origin), at1.val < 8 →
      LearnBefore Mem l found 8#usize before → LearnPlace Mem l now .Yes found 8#usize at1 →
      isHeld = false → ∃ merged out, Link.learn Mem l address mac now .Yes .No = ok (merged, out) := by
    rintro at1 before low kept taken rfl
    obtain ⟨used, next, _⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at1) (y := 1#usize) (by scalar_tac))
    obtain ⟨rows, put, _⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec l.neighbours.to_slice at1
        (learnedRow address mac (learnUntil now l.keep_ms) now before.1 before.2)
        (by rw [length]; exact low))
    obtain ⟨out, remember⟩ := remember_returns
      { l with neighbours := arrayMutBack l.neighbours rows
               neighbours_used := grownUsed l.neighbours_used used } at1 low
    exact ⟨_, out, (learn_effect Mem l address mac now .Yes .No _ _).mpr
      (.added group len foundAt.run held nofun kept taken
        (fun eq => by subst eq; exact absurd low (by decide)) next asMut put remember)⟩
  by_cases low : found.val < 8
  · have notEnd : found ≠ 8#usize := fun eq => by subst eq; exact absurd low (by decide)
    cases isHeld with
    | false =>
      obtain ⟨n, read, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec l.neighbours.to_slice found (by rw [length]; exact low))
      exact write found _ low (.own low (mem_nb_ref l.neighbours) read) (.own notEnd) rfl
    | true =>
      obtain ⟨⟨n, put⟩, index, _⟩ := LinkStationSend.ok_of_spec
        (Slice.index_mut_usize_spec l.neighbours.to_slice found (by rw [length]; exact low))
      cases lock : learnLocks .No n mac now with
      | true =>
        exact ⟨_, _, (learn_effect Mem l address mac now .Yes .No _ _).mpr
          (.locked group len foundAt.run held asMut index lock)⟩
      | false =>
        obtain ⟨out, remember⟩ := remember_returns
          { l with neighbours := arrayMutBack l.neighbours (put
            { n with link := mac, «until» := learnUntil now l.keep_ms, updated := now }) } found low
        exact ⟨_, out, (learn_effect Mem l address mac now .Yes .No _ _).mpr
          (.merged group len foundAt.run held asMut index lock remember)⟩
  · obtain rfl : found = 8#usize := UScalar.eq_of_val_eq (by
      have := foundAt.idx_le
      change found.val = 8
      omega)
    have past : ¬ (8#usize : Usize) < 8#usize := by decide
    obtain rfl : isHeld = false := by
      rw [held_eq_spec, List.getElem?_eq_none (by rw [nb_len_8]; decide)] at held
      exact (Library.ok_inj held).symm
    obtain ⟨given, place⟩ := place_to_teach_spec l now
    have taken : LearnPlace Mem l now .Yes 8#usize 8#usize given := .taught rfl rfl place.run
    by_cases room : given.val < 8
    · exact write given _ room (.none past) taken rfl
    · obtain rfl : given = 8#usize := UScalar.eq_of_val_eq (by
        have := place.le
        change given.val = 8
        omega)
      exact ⟨_, _, (learn_effect Mem l address mac now .Yes .No _ _).mpr
        (.full group len foundAt.run held nofun (.none past) taken)⟩

/-- Every outcome changes the ARP table, its used prefix and its hint alone. -/
theorem NeighbourLearned.frame {l out : ArrayLink} {now : U64} {address : U32}
    {mac : Std.Array U8 6#usize} (learned : NeighbourLearned l now address mac out) :
    out = { l with
      neighbours := out.neighbours
      neighbours_used := out.neighbours_used
      neighbour_hint := out.neighbour_hint } := by
  cases learned with
  | group | locked | full => rfl
  | merged _ _ _ _ _ _ written | renewed _ _ _ _ _ written | added _ _ _ written => exact written.kept

end LinkLayerArp
