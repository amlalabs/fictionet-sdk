import TcpLayer.Lemmas.Flight.Table
import TcpLayer.Effect.Flight.DropSmall

/-! # `Flight::drop_small`

The groups from `first` up to `after_` stay; before and after them the groups that stay
keep their order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM}

private theorem take_snoc {α : Type _} (xs : List α) (x : α) (n : Nat) :
    (xs ++ [x]).take n = xs.take n ++ if xs.length < n then [x] else [] := by
  rw [List.take_append]
  split
  · next lt =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt lt
    rw [show n - xs.length = k + 1 by omega, List.take_succ_cons, List.take_nil]
  · next ge => rw [show n - xs.length = 0 by omega, List.take_zero]

private theorem drop_snoc {α : Type _} (xs : List α) (x : α) (n : Nat) :
    (xs ++ [x]).drop n = xs.drop n ++ if n ≤ xs.length then [x] else [] := by
  rw [List.drop_append]
  split
  · next le => rw [show n - xs.length = 0 by omega, List.drop_zero]
  · next gt =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le gt)
    rw [show n - xs.length = k + 1 by omega, List.drop_succ_cons, List.drop_nil]

/-- `kept` is what a drop leaves of `groups`: the part from `first` up to `after_`, and some
of the groups on each side. -/
def KeptOf (first after_ gone : Nat) (groups kept : List flight.PacketRun) : Prop :=
  ∃ low high, low.Sublist (groups.take first) ∧ high.Sublist (groups.drop after_) ∧
    kept = low ++ (groups.take after_).drop first ++ high ∧
    gone + low.length = min groups.length first

theorem KeptOf.sublist {first after_ gone : Nat} {groups kept : List flight.PacketRun}
    (h : KeptOf first after_ gone groups kept) (order : first ≤ after_) : kept.Sublist groups := by
  obtain ⟨low, high, hlow, hhigh, rfl, _⟩ := h
  have split : groups = groups.take first ++ (groups.take after_).drop first ++ groups.drop after_ := by
    conv_lhs => rw [← List.take_append_drop after_ groups,
      ← List.take_append_drop first (groups.take after_), List.take_take, Nat.min_eq_left order]
  conv_rhs => rw [split]
  exact (hlow.append (List.Sublist.refl _)).append hhigh

theorem KeptOf.refl {first after_ : Nat} (order : first ≤ after_) (groups : List flight.PacketRun) :
    KeptOf first after_ 0 groups groups := by
  refine ⟨_, _, .refl _, .refl _, ?_, by simp [Nat.min_comm]⟩
  conv_lhs => rw [← List.take_append_drop after_ groups,
    ← List.take_append_drop first (groups.take after_), List.take_take, Nat.min_eq_left order]

/-- The groups that a drop keeps in any case are now `gone` places nearer; a second drop keeps
them too. -/
theorem KeptOf.trans {first after_ gone more : Nat} {groups mid kept : List flight.PacketRun}
    (h : KeptOf first after_ gone groups mid) (order : first ≤ after_) (inside : after_ ≤ groups.length)
    (h' : KeptOf (first - gone) (after_ - gone) more mid kept) :
    KeptOf first after_ (gone + more) groups kept := by
  obtain ⟨low, high, hlow, hhigh, rfl, count⟩ := h
  obtain ⟨low', high', hlow', hhigh', rfl, count'⟩ := h'
  have size : low.length = first - gone := by omega
  have middle : ((groups.take after_).drop first).length = after_ - first := by simp; omega
  have front : (low ++ (groups.take after_).drop first).length = after_ - gone := by
    rw [List.length_append, middle]; omega
  rw [List.append_assoc, ← size, List.take_left] at hlow'
  rw [← front, List.drop_left] at hhigh'
  refine ⟨low', high', hlow'.trans hlow, hhigh'.trans hhigh, ?_, ?_⟩
  · rw [← front, List.take_left, ← size, List.drop_left]
  · rw [List.length_append, front] at count'; omega

/-- One more group, dropped. -/
private theorem KeptOf.drop {first after_ gone : Nat} {groups kept : List flight.PacketRun}
    (h : KeptOf first after_ gone groups kept) (g : flight.PacketRun)
    (outside : groups.length < first ∨ after_ ≤ groups.length) :
    KeptOf first after_ (if groups.length < first then gone + 1 else gone) (groups ++ [g]) kept := by
  obtain ⟨low, high, hlow, hhigh, rfl, count⟩ := h
  refine ⟨low, high, ?_, ?_, ?_, ?_⟩
  · rw [take_snoc]; exact hlow.trans (List.sublist_append_left _ _)
  · rw [drop_snoc]; exact hhigh.trans (List.sublist_append_left _ _)
  · rw [take_snoc]
    split
    · rw [drop_snoc, ite_eq_right (by simp; omega), List.append_nil]
    · rw [List.append_nil]
  · rw [List.length_append, List.length_singleton]
    split <;> omega

/-- One more group, kept. -/
private theorem KeptOf.keep {first after_ gone : Nat} {groups kept : List flight.PacketRun}
    (h : KeptOf first after_ gone groups kept) (order : first ≤ after_) (g : flight.PacketRun) :
    KeptOf first after_ gone (groups ++ [g]) (kept ++ [g]) := by
  obtain ⟨low, high, hlow, hhigh, rfl, count⟩ := h
  by_cases below : groups.length < first
  · have none : groups.drop after_ = [] := List.drop_eq_nil_of_le (by omega)
    obtain rfl : high = [] := List.sublist_nil.mp (none ▸ hhigh)
    have empty : (groups.take after_).drop first = [] := List.drop_eq_nil_of_le (by simp; omega)
    refine ⟨low ++ [g], [], ?_, List.nil_sublist _, ?_, ?_⟩
    · rw [take_snoc, ite_eq_left below]; exact hlow.append (List.Sublist.refl _)
    · rw [take_snoc, ite_eq_left (by omega), drop_snoc, ite_eq_right (by simp; omega), empty]
      simp
    · simp only [List.length_append, List.length_singleton]; omega
  · have same : (groups ++ [g]).take first = groups.take first := by
      rw [take_snoc, ite_eq_right below, List.append_nil]
    by_cases inside : groups.length < after_
    · have none : groups.drop after_ = [] := List.drop_eq_nil_of_le (by omega)
      obtain rfl : high = [] := List.sublist_nil.mp (none ▸ hhigh)
      refine ⟨low, [], same ▸ hlow, List.nil_sublist _, ?_, ?_⟩
      · rw [take_snoc, ite_eq_left inside, drop_snoc, ite_eq_left (by simp; omega)]
        simp
      · simp only [List.length_append, List.length_singleton]; omega
    · refine ⟨low, high ++ [g], same ▸ hlow, ?_, ?_, ?_⟩
      · rw [drop_snoc, ite_eq_left (by omega)]; exact hhigh.append (List.Sublist.refl _)
      · rw [take_snoc, ite_eq_right inside]; simp
      · simp only [List.length_append, List.length_singleton]; omega

/-- The rounds of `drop_small` from group `at_` on, with `ring` the groups before the first
round. -/
private theorem drop_small_rounds {head capacity len count first after_ : Usize}
    {small pending : U64}
    {runs0 : Slice assemble.Run} (hhead : head.val < capacity.val)
    (room : 2 * capacity.val ≤ runs0.length) (fits : len.val ≤ capacity.val)
    (order : first.val ≤ after_.val) (ring : List flight.PacketRun) (full : ring.length = capacity.val) :
    ∀ (d : Nat) (at_ kept before : Usize) (tail : flight.PacketRun) (runs : Slice assemble.Run),
      len.val - at_.val ≤ d → at_.val ≤ len.val → runs.length = runs0.length →
      kept.val ≤ at_.val → before.val ≤ at_.val →
      (ringOf runs head.val capacity.val).drop at_.val = ring.drop at_.val →
      KeptOf first.val after_.val before.val (ring.take at_.val)
        ((ringOf runs head.val capacity.val).take kept.val) →
      (0 < kept.val → (ringOf runs head.val capacity.val)[kept.val - 1]? = some tail) →
      ∃ (tail' : flight.PacketRun) (kept' before' : Usize) (runs' : Slice assemble.Run),
        Loop.LoopFold len (DropSmallStep head capacity pending count first after_ small) at_
          (tail, kept, before, runs) (tail', kept', before', runs') ∧
        runs'.length = runs0.length ∧ kept'.val ≤ len.val ∧
        KeptOf first.val after_.val before'.val (ring.take len.val)
          ((ringOf runs' head.val capacity.val).take kept'.val) ∧
        (0 < kept'.val → (ringOf runs' head.val capacity.val)[kept'.val - 1]? = some tail') := by
  intro d
  induction d with
  | zero =>
    intro at_ kept before tail runs hd le same hkept _ _ now last
    have over : ¬ at_ < len := by change ¬ at_.val < len.val; omega
    have ended : at_.val = len.val := by omega
    exact ⟨tail, kept, before, runs, .done over, same, by omega, ended ▸ now, last⟩
  | succ d ih =>
    intro at_ kept before tail runs hd le same hkept hbefore ahead now last
    by_cases more : at_ < len
    · have lt : at_.val < len.val := more
      have bound := usize_le_max len
      have inRing : at_.val < ring.length := by omega
      obtain ⟨place, hplace, hload⟩ := ring_load (runs := runs) (offset := at_) hhead
        (by omega) (by omega)
      have read : (ringOf runs head.val capacity.val)[at_.val]'(by simp; omega) = ring[at_.val] := by
        have := congrArg (fun l => l[0]?) ahead
        simpa [List.getElem?_drop, inRing, show at_.val < capacity.val by omega] using this
      rw [read] at hload
      obtain ⟨gone, hgone, _⟩ := Library.sub_ok at_ kept hkept
      obtain ⟨next, hnext, vnext⟩ := Library.usize_add_ok at_ 1#usize (by simp; omega)
      have vnext' : next.val = at_.val + 1 := by simpa using vnext
      have grown : ring.take next.val = ring.take at_.val ++ [ring[at_.val]] := by
        rw [vnext', List.take_succ_eq_append_getElem inRing]
      have size : (ring.take at_.val).length = at_.val := by simp; omega
      cases drops : dropsGroup count first after_ small pending at_ gone ring[at_.val] with
      | true =>
        have outside : at_.val < first.val ∨ after_.val ≤ at_.val := by
          simp only [dropsGroup, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at drops
          exact drops.1.2
        obtain ⟨before', hbefore', vbefore⟩ : ∃ before' : Usize,
            (if at_ < first then before + 1#usize else ok before) = ok before' ∧
              before'.val = if at_.val < first.val then before.val + 1 else before.val := by
          by_cases low : at_ < first
          · obtain ⟨b, hb, vb⟩ := Library.usize_add_ok before 1#usize (by simp; omega)
            exact ⟨b, by rw [ite_eq_left low, hb], by
              rw [ite_eq_left (show at_.val < first.val from low)]; simpa using vb⟩
          · exact ⟨before, ite_eq_right low, (ite_eq_right (show ¬ at_.val < first.val from low)).symm⟩
        obtain ⟨tail', kept', before'', runs', rounds, rest⟩ := ih next kept before' tail runs
          (by omega) (by omega) same (by omega) (by rw [vbefore]; split <;> omega)
          (by rw [vnext', ← List.drop_drop, ahead, List.drop_drop])
          (by
            have := now.drop ring[at_.val] (by rwa [size])
            rwa [size, ← vbefore, ← grown] at this) last
        exact ⟨tail', kept', before'', runs',
          .step more (.drop hplace hload hgone drops hbefore') hnext rounds, rest⟩
      | false =>
        obtain ⟨dest, runs1, hdest, hstore, size1, ring1⟩ := ring_store (runs := runs)
          (offset := kept) ring[at_.val] hhead (by omega) (by omega)
        obtain ⟨kept1, hkept1, vkept1⟩ := Library.usize_add_ok kept 1#usize (by simp; omega)
        have vkept1' : kept1.val = kept.val + 1 := by simpa using vkept1
        have inKept : kept.val < (ringOf runs head.val capacity.val).length := by simp; omega
        obtain ⟨tail', kept', before'', runs', rounds, rest⟩ := ih next kept1 before ring[at_.val]
          runs1 (by omega) (by omega) (size1.trans same) (by omega) (by omega)
          (by rw [ring1, vnext', List.drop_set, ite_eq_left (by omega), ← List.drop_drop, ahead,
            List.drop_drop])
          (by
            have := now.keep order ring[at_.val]
            rwa [← grown, show (ringOf runs head.val capacity.val).take kept.val ++ [ring[at_.val]] =
              (ringOf runs1 head.val capacity.val).take kept1.val by
                rw [ring1, vkept1', List.take_succ_eq_append_getElem (by simpa using inKept),
                  List.getElem_set_self, List.take_set_of_le (Nat.le_refl _)]] at this)
          (fun _ => by rw [ring1, vkept1', Nat.add_sub_cancel, List.getElem?_set_self inKept])
        exact ⟨tail', kept', before'', runs',
          .step more (.keep hplace hload hgone drops hdest hstore hkept1) hnext rounds, rest⟩
    · have ended : at_.val = len.val := by
        change ¬ at_.val < len.val at more; omega
      exact ⟨tail, kept, before, runs, .done more, same, by omega, ended ▸ now, last⟩

/-- `Flight::drop_small` answers, and what it leaves. -/
theorem flight_drop_small_total {f : flight.Flight E} {arena : E}
    (is_some : f.arena = some arena) (half : f.capacity.val = (lw.view arena).length / 2)
    (hhead : f.head.val < f.capacity.val) (some_group : 0 < f.len.val)
    (fits : f.len.val ≤ f.capacity.val)
    (count first after_ : Usize) (small : U64) (order : first.val ≤ after_.val) :
    ∃ (before len : Usize) (arena' : E) (tail : flight.PacketRun),
      flight.Flight.drop_small eR eM f count first after_ small =
        ok (before, { f with arena := some arena', len, tail }) ∧
      (lw.view arena').length = (lw.view arena).length ∧ len.val ≤ f.len.val ∧
      KeptOf first.val after_.val before.val (flightGroups lw f)
        (flightGroups lw { f with arena := some arena', len, tail }) := by
  obtain ⟨back, hmut, hback⟩ := lw.as_mut arena
  obtain ⟨lastOff, hsub, vsub⟩ := Library.sub_ok f.len 1#usize (by simp; omega)
  have vsub' : lastOff.val = f.len.val - 1 := by simpa using vsub
  obtain ⟨last, runs1, hlast, hspill, size1, ring1⟩ := ring_store (runs := lw.view arena)
    (offset := lastOff) f.tail hhead (by omega) (by omega)
  obtain ⟨tail, kept, before, runs2, rounds, size2, less, now, atEnd⟩ :=
    drop_small_rounds (count := count) (small := small) (pending := f.pending_packet_end) (runs0 := lw.view arena)
      (len := f.len) hhead (by omega) fits order (ringOf runs1 f.head.val f.capacity.val) (by simp)
      f.len.val 0#usize 0#usize 0#usize f.tail runs1 (by simp) (by simp) size1 (by simp) (by simp)
      rfl ⟨[], [], by simp, by simp, by simp, by simp⟩ (by simp)
  have view2 := hback runs2 size2
  refine ⟨before, kept, back runs2, tail,
    (flight_drop_small_effect eR eM f count first after_ small _).mpr
      (.dropped is_some hmut hsub hlast hspill rounds), by rw [view2, size2], less, ?_⟩
  rw [flightGroups_spilled is_some fits, ← vsub', ← ring1]
  convert now using 1
  rw [flightGroups_spilled (arena := back runs2) rfl (by dsimp only; omega)]
  dsimp only
  rw [view2]
  by_cases none : kept.val = 0
  · simp [none]
  · obtain ⟨inRing, same⟩ := List.getElem?_eq_some_iff.mp (atEnd (by omega))
    rw [← same, List.set_getElem_self]

end TcpLayerFlight
