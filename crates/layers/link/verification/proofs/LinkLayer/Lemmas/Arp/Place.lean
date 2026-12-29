import LinkLayer.Effect.FreePlace
import LinkLayer.Effect.OldestOf
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Effect.PlaceToAdd

/-! # The place a new address takes in the ARP cache

`oldest_of_spec` reads `Link::oldest_of` over the table's places: the place it
answers gives way to an address made by `origin` (`givesWay`) and, of those that
do, runs out first; when it answers none, no place does. `place_for_spec` reads `Link::place_for` the
same way: the place it answers is free (`Link::free_place`), gives way to a
peer's address, or, for a lookup of this host's, gives way to one of its
own; when it answers none, no place is any of these. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What `oldest_of_spec` gives about `r`. -/
structure OldestOfPost (s : lm.State) (now : U64) (origin : Origin) (r : Usize) : Prop where
  run : fictionet_layer_link.Link.oldest_of lm.mem s now origin = ok r
  le : r.val ≤ s.neighbours.val.length
  found : r.val < s.neighbours.val.length → ∃ n, s.neighbours.val[r.val]? = some n ∧ givesWay n origin now = true ∧
    ∀ m ∈ s.neighbours.val, givesWay m origin now = true → n.until.val ≤ m.until.val
  none : r.val = s.neighbours.val.length → ∀ n ∈ s.neighbours.val, givesWay n origin now = false

private theorem table_len (s : lm.State) : (Slice.len s.neighbours.to_slice).val = s.neighbours.val.length := by
  simp [Slice.len, nb_slice_val]

/-- `oldest_of`'s fold from place `i`: the place it answers is the one it
started with or gives way, with its `until` beside it; that `until` is no later
than the one it started with or one of a place from `i` that gives way; and it
answers none only from none with no place from `i` giving way. -/
private theorem oldest_fold (s : lm.State) (now : U64) (origin : Origin) :
    ∀ (k : Nat) (i : Usize) (acc : Usize × U64), s.neighbours.val.length - i.val = k → i.val ≤ s.neighbours.val.length →
      ∃ last, Loop.LoopFold (Slice.len s.neighbours.to_slice)
          (OldestStep s.neighbours.to_slice now origin (Slice.len s.neighbours.to_slice)) i acc last ∧
        (last = acc ∨ ∃ n, s.neighbours.val[last.1.val]? = some n ∧ givesWay n origin now = true ∧
          last.2 = n.until) ∧
        ((acc.1.val ≠ s.neighbours.val.length → last.2.val ≤ acc.2.val) ∧
          ∀ j, i.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n → givesWay n origin now = true →
            last.2.val ≤ n.until.val) ∧
        (last.1.val = s.neighbours.val.length → acc.1.val = s.neighbours.val.length ∧
          ∀ j, i.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n → givesWay n origin now = false) := by
  have hlen8 := table_len s
  intro k
  induction k with
  | zero =>
    intro i acc hk hle
    exact ⟨acc, .done (by omega), Or.inl rfl, ⟨fun _ => Nat.le_refl _, fun j h1 h2 => by omega⟩,
      fun h => ⟨h, fun j h1 h2 => by omega⟩⟩
  | succ k ih =>
    intro i acc hk hle
    obtain ⟨best, bestUntil⟩ := acc
    have hlt : i.val < s.neighbours.val.length := by omega
    have hat8 : i.val < s.neighbours.val.length := hlt
    obtain ⟨n, read, hnv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.neighbours.to_slice i
        (by simp [Slice.length, nb_slice_val]; exact hlt))
    have hget : s.neighbours.val[i.val]? = some n := by
      rw [List.getElem?_eq_getElem hat8]; simp only [nb_slice_val] at hnv; rw [hnv]
    obtain ⟨i1, inc, i1v⟩ := Loop.loopIndex_next i (Slice.len s.neighbours.to_slice) (by omega)
    cases replaces : replacesBest n origin now (Slice.len s.neighbours.to_slice) best bestUntil with
    | true =>
      obtain ⟨last, fold, found, ⟨start, first⟩, none⟩ := ih i1 (i, n.until) (by omega) (by omega)
      obtain ⟨gives, sooner⟩ : givesWay n origin now = true ∧
          (best = Slice.len s.neighbours.to_slice ∨ n.until < bestUntil) := by
        simpa only [replacesBest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using replaces
      have here : last.2.val ≤ n.until.val := start (by show ¬ i.val = s.neighbours.val.length; omega)
      refine ⟨last, .step (by omega) (.take read replaces) inc fold,
        Or.inr ?_, ⟨fun some => ?_, fun j low high m hm givesM => ?_⟩, fun h => ?_⟩
      · rcases found with same | other
        · rw [same]; exact ⟨n, hget, gives, rfl⟩
        · exact other
      · rcases sooner with isCount | less
        · exact absurd (by rw [isCount]; exact hlen8) some
        · exact here.trans (Nat.le_of_lt less)
      · by_cases atI : j = i.val
        · subst atI
          rw [hget] at hm
          cases hm
          exact here
        · exact first j (by omega) high m hm givesM
      · obtain ⟨startNone, -⟩ := none h
        exact absurd startNone (by show ¬ i.val = s.neighbours.val.length; omega)
    | false =>
      obtain ⟨last, fold, found, ⟨start, first⟩, none⟩ := ih i1 (best, bestUntil) (by omega) (by omega)
      refine ⟨last, .step (by omega) (.keep read replaces) inc fold, found,
        ⟨start, fun j low high m hm givesM => ?_⟩, fun h => ?_⟩
      · by_cases atI : j = i.val
        · subst atI
          rw [hget] at hm
          cases hm
          simp only [replacesBest, givesM, Bool.true_and, Bool.or_eq_false_iff, decide_eq_false_iff_not]
            at replaces
          obtain ⟨notCount, notSooner⟩ := replaces
          exact (start fun eq => notCount (UScalar.eq_of_val_eq (by rw [hlen8]; exact eq))).trans
            (Nat.not_lt.mp notSooner)
        · exact first j (by omega) high m hm givesM
      obtain ⟨empty, rest⟩ := none h
      refine ⟨empty, fun j hj1 hj2 m hm => ?_⟩
      by_cases here : j = i.val
      · subst here
        rw [hget] at hm
        cases hm
        have isCount : best = Slice.len s.neighbours.to_slice :=
          UScalar.eq_of_val_eq (by rw [hlen8]; exact empty)
        simpa [replacesBest, isCount] using replaces
      · exact rest j (by omega) hj2 m hm

theorem oldest_of_spec (s : lm.State) (now : U64) (origin : Origin) :
    ∃ r, OldestOfPost s now origin r := by
  have hlen8 := table_len s
  obtain ⟨last, fold, found, ⟨-, first⟩, none⟩ := oldest_fold s now origin s.neighbours.val.length 0#usize
    (Slice.len s.neighbours.to_slice, core.num.U64.MAX) rfl (Nat.zero_le _)
  have within : last.1.val ≤ s.neighbours.val.length := by
    rcases found with same | ⟨n, hn, -⟩
    · rw [same]; exact hlen8.le
    · by_contra outside
      rw [List.getElem?_eq_none (by omega)] at hn
      cases hn
  refine ⟨last.1, { run := (oldest_of_effect lm.mem s now origin _).mpr
                      (.scan (mem_nb_ref s.neighbours) fold),
                    le := within, found := fun lt => ?_, none := fun eq n mem => ?_ }⟩
  · rcases found with same | gives
    · rw [same] at lt
      change (Slice.len s.neighbours.to_slice).val < s.neighbours.val.length at lt
      omega
    · obtain ⟨n, hn, givesN, until_⟩ := gives
      refine ⟨n, hn, givesN, fun m mem givesM => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      rw [← until_]
      exact first j (Nat.zero_le _) (hj) _ (List.getElem?_eq_getElem hj) givesM
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    have hj8 : j < s.neighbours.val.length := hj
    obtain ⟨-, noneGives⟩ := none eq
    exact noneGives j (Nat.zero_le _) hj8 _ (List.getElem?_eq_getElem hj)

/-- What `place_for_spec` gives about `r`. -/
structure PlaceForPost (s : lm.State) (now : U64) (origin : Origin) (r : Usize) : Prop where
  run : fictionet_layer_link.Link.place_for lm.mem s now origin = ok r
  le : r.val ≤ s.neighbours.val.length
  found : r.val < s.neighbours.val.length → ∃ n, s.neighbours.val[r.val]? = some n ∧
    (ArpSlotReusable n now ∨
      givesWay n .Peer now = true ∨ (origin = .Ours ∧ givesWay n .Ours now = true))
  /-- A peer's packet takes a place in use only when none is free, and then the one that runs out first. -/
  first : origin = .Peer → r.val < s.neighbours.val.length → ∀ n, s.neighbours.val[r.val]? = some n →
    ArpSlotReusable n now ∨
      givesWay n .Peer now = true ∧ ∀ m ∈ s.neighbours.val,
        ¬ ArpSlotReusable m now ∧
          (givesWay m .Peer now = true → n.until.val ≤ m.until.val)
  none : r.val = s.neighbours.val.length → ∀ n ∈ s.neighbours.val,
    ¬ ArpSlotReusable n now ∧
      givesWay n .Peer now = false ∧ (origin = .Ours → givesWay n .Ours now = false)

theorem place_for_spec (s : lm.State) (now : U64) (origin : Origin) :
    ∃ r, PlaceForPost s now origin r := by
  have count := neighbours_len_eq s
  obtain ⟨p, free⟩ := free_arp_place_read s now
  obtain ⟨peer, oldest⟩ := oldest_of_spec s now .Peer
  obtain ⟨own, owned⟩ := oldest_of_spec s now .Ours
  by_cases inside : p < s.neighbours.to_slice.len
  · refine ⟨p, { run := (place_for_effect lm.mem s now origin p).mpr (.free count free.run inside),
                 le := free.le, found := fun lt => ?_, first := fun _ lt n hn => ?_,
                 none := fun eq => absurd eq (by scalar_tac) }⟩
    · obtain ⟨n, hn, h⟩ := free.found lt
      exact ⟨n, hn, Or.inl h⟩
    · obtain ⟨n', hn', h⟩ := free.found lt
      obtain rfl : n' = n := Option.some.inj (hn'.symm.trans hn)
      exact Or.inl h
  · have full : p.val = s.neighbours.val.length := by have := free.le; scalar_tac
    by_cases taken : peer < s.neighbours.to_slice.len ∨ origin = .Peer
    · refine ⟨peer, { run := (place_for_effect lm.mem s now origin peer).mpr
                          (.peer count free.run inside oldest.run taken),
                      le := oldest.le, found := fun lt => ?_, first := fun _ lt n hn => ?_,
                      none := fun eq n mem => ?_ }⟩
      · obtain ⟨n, hn, gives, -⟩ := oldest.found lt
        exact ⟨n, hn, Or.inr (Or.inl gives)⟩
      · obtain ⟨n', hn', gives, sooner⟩ := oldest.found lt
        obtain rfl : n' = n := Option.some.inj (hn'.symm.trans hn)
        exact Or.inr ⟨gives, fun m mem => ⟨free.full full m mem, sooner m mem⟩⟩
      · refine ⟨free.full full n mem, oldest.none eq n mem, fun ours => ?_⟩
        rcases taken with lt | peerOrigin
        · exact absurd eq (by scalar_tac)
        · rw [peerOrigin] at ours
          cases ours
    · have noPeer : ¬ peer < s.neighbours.to_slice.len := fun h => taken (Or.inl h)
      have lookup : origin = .Ours := by
        cases origin with
        | Ours => rfl
        | Peer => exact absurd (Or.inr rfl) taken
      have peerNone : peer.val = s.neighbours.val.length := by have := oldest.le; scalar_tac
      refine ⟨own, { run := (place_for_effect lm.mem s now origin own).mpr
                         (.ours count free.run inside oldest.run noPeer lookup owned.run),
                     le := owned.le, found := fun lt => ?_,
                     first := fun peer => (by rw [lookup] at peer; cases peer),
                     none := fun eq n mem => ?_ }⟩
      · obtain ⟨n, hn, gives, -⟩ := owned.found lt
        exact ⟨n, hn, Or.inr (Or.inr ⟨lookup, gives⟩)⟩
      · exact ⟨free.full full n mem, oldest.none peerNone n mem, fun _ => owned.none eq n mem⟩

/-- The sender of a peer's packet takes no place or the one of `place_for`. -/
theorem place_to_add_run {s : lm.State} {now : U64} {r : Usize} (address : U32) (few : s.addresses_len.val ≤ 4)
    (offered : Link.place_for lm.mem s now .Peer = ok r) :
    Link.place_to_add lm.mem s address now = ok s.neighbours.to_slice.len ∨ Link.place_to_add lm.mem s address now = ok r := by
  have ours := ours_spec s address few
  by_cases refused : address = 0#u32 ∨ address ∈ s.addresses.val.take s.addresses_len.val
  · exact .inl ((place_to_add_effect lm.mem s address now _).mpr
      (.none (refused.imp_right fun own => by rw [ours, decide_eq_true own]) (neighbours_len_eq s)))
  · obtain ⟨given, other⟩ := not_or.mp refused
    exact .inr ((place_to_add_effect lm.mem s address now _).mpr
      (.peer given (by rw [ours, decide_eq_false other]) offered))

end LinkLayerArp
