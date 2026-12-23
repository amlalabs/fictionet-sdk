import StackProofs.Effect.Stack.LearnNeighbour4
import IpLayer.Effect.Ip.Unblocked
import FictionetStack
import LinkLayer.Effect.Learn
import LinkLayer.Lemmas.Arp.Hint.Learn
import LinkLayer.Lemmas.Arp.Place

/-! The public IPv4 neighbour call at the stack's own clock: each of its outcomes, the ignored
ones included. The call answers nothing, so an ignored one looks the same to its caller. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open LinkLayerState LinkLayerArp LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

variable {R MB : Usize}

/-- What the call reads of the ARP table: the used prefix and the hint agree with the rows, and no
address has two rows. -/
structure NeighbourTableReady (l : ArrayLink) : Prop where
  coherent : LinkCoherent l
  distinct : ∀ i j, i < 8 → j < 8 → i ≠ j → ∀ m n, l.neighbours.val[i]? = some m →
    l.neighbours.val[j]? = some n → m.kept ≠ .Empty → n.kept ≠ .Empty → m.address ≠ n.address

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
      (noPlace : Link.place_for Mem l now .Peer = ok 8#usize) : NeighbourLearned l now address mac l
  /-- The address's own row, unresolved or past its time, is written anew. -/
  | renewed {i : Usize} {row : Neighbour} {out : ArrayLink}
      (ordinary : Link.arp_group4 Mem l address = ok false)
      (at_ : l.neighbours.val[i.val]? = some row) (kept : row.kept ≠ .Empty)
      (named : row.address = address) (stale : ¬ (row.kept = .Resolved ∧ now.val < row.until.val))
      (written : NeighbourWritten l i
        (learnedRow address mac (learnUntil now l.keep_ms) now row.asked row.origin) out) :
      NeighbourLearned l now address mac out
  /-- A new address takes the place `place_for` gives a peer. -/
  | added {i : Usize} {out : ArrayLink} (ordinary : Link.arp_group4 Mem l address = ok false)
      (unknown : ∀ n ∈ l.neighbours.val, n.kept ≠ .Empty → n.address ≠ address)
      (chosen : Link.place_for Mem l now .Peer = ok i)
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

theorem NeighbourTableReady.tail {l : ArrayLink} (ready : NeighbourTableReady l) :
    ∀ j, l.neighbours_used.val ≤ j → j < 8 → ∀ n, l.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.until = 0#u64 := fun j low high n at_ =>
  ready.coherent.tail_empty j low (by rw [slice_len_8]; exact high) n
    (by rw [slice_getElem_eq_array]; exact at_)

/-- Where the table keeps `address`. -/
theorem neighbour_place {l : ArrayLink} (ready : NeighbourTableReady l) (address : U32) :
    ∃ found, PlaceOfSpecPost l address found := by
  have used := ready.coherent.used_le
  rw [slice_len_8] at used
  have hint : l.neighbour_hint.until ≠ 0#u64 →
      l.neighbour_hint.at.val < l.neighbours_used.val ∧
      ∃ n, l.neighbours.val[l.neighbour_hint.at.val]? = some n ∧
        n.kept = .Resolved ∧ n.address = l.neighbour_hint.address ∧
        n.link = l.neighbour_hint.link ∧ n.until = l.neighbour_hint.until := fun set => by
    obtain ⟨low, n, at_, rest⟩ := ready.coherent.hint_valid set
    exact ⟨low, n, by rwa [slice_getElem_eq_array] at at_, rest⟩
  exact place_of_spec l address ready.distinct ⟨used, ready.tail⟩ hint

/-- `Link.learn` in the form the public call makes it, at any clock, is one of the outcomes. -/
theorem neighbourLearned_of_run {l out : ArrayLink} {now : U64} {address : U32}
    {mac : Std.Array U8 6#usize} {merged : Bool} (ready : NeighbourTableReady l)
    (ran : Link.learn Mem l address mac now .Yes .No = ok (merged, out)) :
    NeighbourLearned l now address mac out := by
  obtain ⟨found, foundAt⟩ := neighbour_place ready address
  have tail := ready.tail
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
    | other lacks none =>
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
    | other lacks given =>
      subst lacks
      have unknown : ∀ n ∈ l.neighbours.val, n.kept ≠ .Empty → n.address ≠ address := by
        intro n mem
        obtain ⟨j, high, rfl⟩ := List.getElem_of_mem mem
        exact foundAt.none_before j (by rw [nb_len_8] at high; exact high) _
          (List.getElem?_eq_getElem high)
      cases kept with
      | own inside' _ _ => exact absurd (show (8#usize : Usize).val < 8 from inside') (by decide)
      | none _ => exact .added ordinary unknown given row

/-- Writing at a row of the same address, or an address no row has, leaves addresses distinct. -/
private theorem NeighbourWritten.distinct {l out : ArrayLink} {i : Usize} {row : Neighbour}
    (ready : NeighbourTableReady l) (written : NeighbourWritten l i row out)
    (fresh : ∀ j, j < 8 → j ≠ i.val → ∀ n, l.neighbours.val[j]? = some n → n.kept ≠ .Empty →
      n.address ≠ row.address) :
    ∀ j k, j < 8 → k < 8 → j ≠ k → ∀ m n, out.neighbours.val[j]? = some m →
      out.neighbours.val[k]? = some n → m.kept ≠ .Empty → n.kept ≠ .Empty →
      m.address ≠ n.address := by
  intro j k jLow kLow apart m n atJ atK mKept nKept
  rw [written.rows] at atJ atK
  have inside : i.val < l.neighbours.val.length := by rw [nb_len_8]; exact written.place
  by_cases atI : j = i.val
  · subst atI
    rw [List.getElem?_set_self inside, Option.some.injEq] at atJ
    subst atJ
    rw [List.getElem?_set_ne apart] at atK
    exact (fresh k kLow (Ne.symm apart) n atK nKept).symm
  · rw [List.getElem?_set_ne (Ne.symm atI)] at atJ
    by_cases atI' : k = i.val
    · subst atI'
      rw [List.getElem?_set_self inside, Option.some.injEq] at atK
      subst atK
      exact fresh j jLow atI m atJ mKept
    · rw [List.getElem?_set_ne (Ne.symm atI')] at atK
      exact ready.distinct j k jLow kLow apart m n atJ atK mKept nKept

/-- The table stays ready for the next call. -/
theorem neighbour_learn_keeps_ready {l out : ArrayLink} {now : U64} {address : U32}
    {mac : Std.Array U8 6#usize} {merged : Bool} (ready : NeighbourTableReady l)
    (ran : Link.learn Mem l address mac now .Yes .No = ok (merged, out)) :
    NeighbourTableReady out := by
  refine ⟨learn_preserves_coherent ready.coherent ran, ?_⟩
  have own : ∀ {i : Usize} {row : Neighbour}, l.neighbours.val[i.val]? = some row →
      row.kept ≠ .Empty → row.address = address → i.val < 8 → ∀ j, j < 8 → j ≠ i.val →
      ∀ n, l.neighbours.val[j]? = some n → n.kept ≠ .Empty → n.address ≠ address :=
    fun at_ kept named low j high apart n atJ nKept same =>
      ready.distinct j _ high low apart n _ atJ at_ nKept kept (same.trans named.symm)
  cases neighbourLearned_of_run ready ran with
  | group | locked | full => exact ready.distinct
  | merged _ at_ resolved named _ _ written =>
    refine written.distinct ready ?_
    dsimp only
    rw [named]
    exact own at_ (by rw [resolved]; exact nofun) named written.place
  | renewed _ at_ kept named _ written =>
    exact written.distinct ready (own at_ kept named written.place)
  | added _ unknown _ written =>
    exact written.distinct ready fun j _ _ n atJ kept =>
      unknown n (List.mem_of_getElem? atJ) kept

private theorem remember_returns (l : ArrayLink) (i : Usize) (low : i.val < 8) :
    ∃ out, Link.remember_neighbour Mem l i = ok out := by
  obtain ⟨n, read, _⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec l.neighbours.to_slice i
      (by simp [Slice.length, Array.val_to_slice, l.neighbours.property]; exact low))
  exact ⟨_, (remember_neighbour_effect Mem l _ i).mpr (.ok (mem_nb_ref l.neighbours) read)⟩

/-- `Link.learn` returns at every ready table. -/
theorem neighbour_learn_returns {l : ArrayLink} (ready : NeighbourTableReady l) (now : U64)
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
      LearnBefore Mem l found 8#usize before → LearnPlace Mem l now found 8#usize at1 →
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
      (.added group len foundAt.run held rfl kept taken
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
    obtain ⟨given, place⟩ := place_for_spec l now .Peer
    by_cases room : given.val < 8
    · exact write given _ room (.none past) (.other rfl place.run) rfl
    · obtain rfl : given = 8#usize := UScalar.eq_of_val_eq (by
        have := place.le
        change given.val = 8
        omega)
      exact ⟨_, _, (learn_effect Mem l address mac now .Yes .No _ _).mpr
        (.full group len foundAt.run held rfl (.none past) (.other rfl place.run))⟩

/-- The public call returns where the transports' `unblocked` does, in one of those outcomes at the stack's
clock, with the table ready for the next call. The link's table changes, IP's deferral is cleared, and the
transports are told that they may send. -/
theorem interface_learn_neighbour4 {U : Type} {above : Upper U} {u u' : U} (i : iface.InterfaceOf R MB)
    (address : U32) (mac : Std.Array U8 6#usize) (ready : NeighbourTableReady i.stack.link)
    (heard : above.unblocked u = ok u') :
    ∃ link, (do let (stack, back) ← iface.InterfaceOf.stack_mut i
                let (stack', told) ← Stack.learn_neighbour4 above stack u address mac
                ok (back stack', told)) = ok ({ i with stack := { i.stack with
                  link := link, ip := { i.stack.ip with deferred_at := core.num.U64.MAX, retry := none } } }, u') ∧
      NeighbourLearned i.stack.link i.stack.last_now address mac link ∧
      NeighbourTableReady link := by
  obtain ⟨merged, link, ran⟩ := neighbour_learn_returns ready i.stack.last_now address mac
  refine ⟨link, ?_, neighbourLearned_of_run ready ran, neighbour_learn_keeps_ready ready ran⟩
  have whole := StackEffect.learn_neighbour4_of (above := above) (s := i.stack) ran
    (IpEffect.ip_unblocked_effect (StackEffect.stackMem R MB) i.stack.ip) heard
  simp only [iface.InterfaceOf.stack_mut, whole, bind_ok, Std.uncurry_apply_pair]

end StackGlue.Poll
