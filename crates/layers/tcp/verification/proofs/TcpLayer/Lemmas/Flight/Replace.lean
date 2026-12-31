import TcpLayer.Lemmas.Flight.DropSmall
import TcpLayer.Effect.Flight.Single
import TcpLayer.Effect.Flight.CountNonEmpty
import TcpLayer.Effect.Flight.ShiftGroups
import TcpLayer.Effect.Flight.WriteParts
import TcpLayer.Effect.Flight.ReplaceGroups
import Library
import TcpLayer.Effect.Flight.PacketRunEmpty

/-! # `Flight::replace_groups`

The non-empty parts take the place of the groups from `first` up to `after_`. A full table
drops groups of small packets for them; when that is not enough, all groups and the retry
go. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

/-- Non-empty `PacketRun` elements of a list (`start < end`). -/
def nonEmptyParts (L : List flight.PacketRun) : List flight.PacketRun :=
  L.filter (fun p => decide (p.start < p.end))

theorem packet_run_single_total (start end_ : U64) {maxBound textBound : Nat}
    (hle : start.val ≤ end_.val) (hspan : end_.val - start.val ≤ 1073741826)
    (hmax : end_.val ≤ maxBound) (htext : end_.val ≤ textBound) :
    ∃ g : flight.PacketRun, flight.PacketRun.single start end_ = ok g ∧ g.sent_at = flight.RESENT ∧
      (g.start.val < g.end.val →
        g.start = start ∧ g.end = end_ ∧
        PacketGroupWf (g.start.val, g.end.val, g.packet_len.val) maxBound textBound) := by
  obtain ⟨plen, hsub, hplenv⟩ := Library.sub_ok end_ start hle
  have hmin := flight_smallest_mss_eq
  by_cases hsm : plen ≤ 16#u64
  · exact ⟨flight.PacketRun.EMPTY, (packet_run_single_effect start end_ _).mpr (.small hsub hmin hsm),
      by rw [flight.PacketRun.EMPTY_eq], fun h => by simp [flight.PacketRun.EMPTY_eq] at h⟩
  · have hgt : 16 < plen.val := Nat.lt_of_not_le hsm
    exact ⟨_, (packet_run_single_effect start end_ _).mpr (.kept hsub hmin hsm), rfl,
      fun _ => ⟨rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        hplenv ▸ Nat.dvd_refl _, hmax, htext⟩⟩

theorem flight_count_non_empty_total (parts : Slice flight.PacketRun) :
    ∃ cnt : Usize, flight.count_non_empty parts = ok cnt ∧
      cnt.val = (nonEmptyParts parts.val).length := by
  have h1u : (1#usize).val = 1 := rfl
  have hlen_max : parts.val.length ≤ Usize.max := by scalar_tac
  suffices hloop : ∀ (d : Nat) (i acc : Usize), parts.val.length - i.val ≤ d →
      i.val ≤ parts.val.length → acc.val ≤ i.val →
      ∃ out : Usize, Loop.LoopFold (Slice.len parts) (CountNonEmptyStep parts) i acc out ∧
        out.val = acc.val + (nonEmptyParts (parts.val.drop i.val)).length by
    obtain ⟨cnt, hrun, hcntv⟩ := hloop parts.val.length 0#usize 0#usize (by simp) (by simp) (by simp)
    exact ⟨cnt, (flight_count_non_empty_effect parts cnt).mpr hrun, by simpa using hcntv⟩
  intro d
  induction d with
  | zero =>
    intro i acc hd hi hacc
    have hge : ¬ i < Slice.len parts := by
      change ¬ i.val < (Slice.len parts).val; simp [Slice.len]; omega
    have hdrop : parts.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨acc, .done hge, by simp [nonEmptyParts, hdrop]⟩
  | succ d ih =>
    intro i acc hd hi hacc
    by_cases hlt : i < Slice.len parts
    · have hltv : i.val < parts.val.length := by
        simpa [Slice.len, Slice.length] using hlt
      obtain ⟨pr, hread, hpr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec parts i hltv)
      obtain ⟨i1, hi1, hi1v⟩ := Library.usize_add_ok i 1#usize (by omega)
      have hdrop : parts.val.drop i.val = pr :: parts.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons hltv, hpr_eq]
      by_cases hne : pr.start < pr.end
      · obtain ⟨acc1, hadd, hacc1v⟩ := Library.usize_add_ok acc 1#usize (by omega)
        obtain ⟨out, hrest, houtv⟩ := ih i1 acc1 (by omega) (by omega) (by omega)
        refine ⟨out, .step hlt (.inc hread hne hadd) hi1 hrest, ?_⟩
        rw [hdrop]; simp only [nonEmptyParts, List.filter_cons, decide_eq_true hne, ↓reduceIte, List.length_cons]
        have hi1_eq : i1.val = i.val + 1 := by omega
        rw [hi1_eq] at houtv; simp only [nonEmptyParts] at houtv; omega
      · obtain ⟨out, hrest, houtv⟩ := ih i1 acc (by omega) (by omega) (by omega)
        refine ⟨out, .step hlt (.skip hread hne) hi1 hrest, ?_⟩
        rw [hdrop]; simp only [nonEmptyParts, List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        have hi1_eq : i1.val = i.val + 1 := by omega
        rw [hi1_eq] at houtv; simp only [nonEmptyParts] at houtv; omega
    · have hge : parts.val.length ≤ i.val := by
        change ¬ i.val < (Slice.len parts).val at hlt; simp [Slice.len] at hlt; omega
      have hdrop : parts.val.drop i.val = [] := List.drop_eq_nil_of_le hge
      exact ⟨acc, .done hlt, by simp [nonEmptyParts, hdrop]⟩

/-- The groups after `after_` move left by `shift`: from `at_` on none has moved. -/
private theorem shift_left_rounds {head capacity len after_ shift : Usize}
    {runs0 : Slice assemble.Run} (hhead : head.val < capacity.val)
    (room : 2 * capacity.val ≤ runs0.length) (fits : len.val ≤ capacity.val)
    (left : shift.val ≤ after_.val) (some_shift : 0 < shift.val) (ring : List flight.PacketRun)
    (full : ring.length = capacity.val) :
    ∀ (d : Nat) (at_ : Usize) (runs : Slice assemble.Run), len.val - at_.val ≤ d →
      after_.val ≤ at_.val → at_.val ≤ len.val → runs.length = runs0.length →
      (∀ k, k + shift.val < at_.val ∨ at_.val ≤ k →
        (ringOf runs head.val capacity.val)[k]? =
          if after_.val ≤ k + shift.val ∧ k + shift.val < at_.val then ring[k + shift.val]?
          else ring[k]?) →
      ∃ runs' : Slice assemble.Run,
        Loop.LoopFold len (ShiftLeftStep head capacity shift) at_ runs runs' ∧
        runs'.length = runs0.length ∧
        (∀ k, k + shift.val < len.val →
          (ringOf runs' head.val capacity.val)[k]? =
            if after_.val ≤ k + shift.val then ring[k + shift.val]? else ring[k]?) := by
  intro d
  induction d with
  | zero =>
    intro at_ runs hd ge le size moved
    refine ⟨runs, .done (show ¬ at_.val < len.val by omega), size, fun k hk => ?_⟩
    rw [moved k (by omega)]
    by_cases h : after_.val ≤ k + shift.val
    · rw [ite_eq_left h, ite_eq_left ⟨h, by omega⟩]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.1)]
  | succ d ih =>
    intro at_ runs hd ge le size moved
    by_cases more : at_ < len
    · have lt : at_.val < len.val := more
      have bound := usize_le_max len
      obtain ⟨src, hsrc, hload⟩ := ring_load (runs := runs) (offset := at_) hhead
        (by omega) (by omega)
      have inRing : at_.val < (ringOf runs head.val capacity.val).length := by simp; omega
      have read : ring[at_.val]? = some (ringOf runs head.val capacity.val)[at_.val] := by
        rw [← List.getElem?_eq_getElem inRing, moved at_.val (Or.inr (Nat.le_refl _)),
          ite_eq_right (by omega)]
      obtain ⟨doff, hdoff, vdoff⟩ := Library.sub_ok at_ shift (by omega)
      obtain ⟨dst, runs1, hdst, hstore, size1, ring1⟩ := ring_store (runs := runs) (offset := doff)
        (ringOf runs head.val capacity.val)[at_.val] hhead (by omega) (by omega)
      obtain ⟨next, hnext, vnext⟩ := Library.usize_add_ok at_ 1#usize (by simp; omega)
      have vnext' : next.val = at_.val + 1 := by simpa using vnext
      obtain ⟨runs', rounds, rest⟩ := ih next runs1 (by omega) (by omega) (by omega)
        (size1.trans size) (fun k hk => by
          rw [ring1, List.getElem?_set]
          by_cases here : doff.val = k
          · have back : k + shift.val = at_.val := by omega
            rw [ite_eq_left here, ite_eq_left (by simp; omega), ite_eq_left (by omega), back, read]
          · rw [ite_eq_right here, moved k (by omega)]
            by_cases h : after_.val ≤ k + shift.val ∧ k + shift.val < at_.val
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)])
      exact ⟨runs', .step more (.mk hsrc hload hdoff hdst hstore) hnext rounds, rest⟩
    · exact ih at_ runs (by change ¬ at_.val < len.val at more; omega) ge le size moved

/-- The groups after `after_` move right by `shift`: up to `at_` none has moved. -/
private theorem shift_right_rounds {head capacity len after_ shift : Usize}
    {runs0 : Slice assemble.Run} (hhead : head.val < capacity.val)
    (room : 2 * capacity.val ≤ runs0.length) (fits : len.val + shift.val ≤ capacity.val)
    (ring : List flight.PacketRun) (full : ring.length = capacity.val) :
    ∀ (d : Nat) (at_ : Usize) (runs : Slice assemble.Run), at_.val - after_.val ≤ d →
      after_.val ≤ at_.val → at_.val ≤ len.val → runs.length = runs0.length →
      (∀ k, k < at_.val ∨ at_.val + shift.val ≤ k ∧ k < len.val + shift.val →
        (ringOf runs head.val capacity.val)[k]? =
          if k < at_.val then ring[k]? else ring[k - shift.val]?) →
      ∃ runs' : Slice assemble.Run,
        Loop.LoopWhile (ShiftRightStep head capacity after_ shift) (ShiftRightDone after_)
          (runs, at_) runs' ∧
        runs'.length = runs0.length ∧
        (∀ k, k < after_.val ∨ after_.val + shift.val ≤ k ∧ k < len.val + shift.val →
          (ringOf runs' head.val capacity.val)[k]? =
            if k < after_.val then ring[k]? else ring[k - shift.val]?) := by
  intro d
  induction d with
  | zero =>
    intro at_ runs hd ge le size moved
    have same : at_.val = after_.val := by omega
    exact ⟨runs, .done (.mk (show ¬ after_.val < at_.val by omega)), size, same ▸ moved⟩
  | succ d ih =>
    intro at_ runs hd ge le size moved
    by_cases more : at_ > after_
    · have lt : after_.val < at_.val := more
      have bound := usize_le_max capacity
      obtain ⟨at1, hat1, vat1⟩ := Library.sub_ok at_ 1#usize (by simp; omega)
      have vat1' : at1.val = at_.val - 1 := by simpa using vat1
      obtain ⟨src, hsrc, hload⟩ := ring_load (runs := runs) (offset := at1) hhead
        (by omega) (by omega)
      have inRing : at1.val < (ringOf runs head.val capacity.val).length := by simp; omega
      have read : ring[at1.val]? = some (ringOf runs head.val capacity.val)[at1.val] := by
        rw [← List.getElem?_eq_getElem inRing, moved at1.val (Or.inl (by omega)),
          ite_eq_left (by omega)]
      obtain ⟨doff, hdoff, vdoff⟩ := Library.usize_add_ok at1 shift (by omega)
      obtain ⟨dst, runs1, hdst, hstore, size1, ring1⟩ := ring_store (runs := runs) (offset := doff)
        (ringOf runs head.val capacity.val)[at1.val] hhead (by omega) (by omega)
      obtain ⟨runs', rounds, rest⟩ := ih at1 runs1 (by omega) (by omega) (by omega)
        (size1.trans size) (fun k hk => by
          rw [ring1, List.getElem?_set]
          by_cases here : doff.val = k
          · have back : k - shift.val = at1.val := by omega
            rw [ite_eq_left here, ite_eq_left (by simp; omega), ← read]
            split
            · rw [show k = at1.val by omega]
            · rw [back]
          · rw [ite_eq_right here, moved k (by omega)]
            by_cases h : k < at1.val
            · rw [ite_eq_left h, ite_eq_left (by omega)]
            · rw [ite_eq_right h, ite_eq_right (by omega)])
      exact ⟨runs', .step (.mk more hat1 hsrc hload hdoff hdst hstore) rounds, rest⟩
    · exact ih at_ runs (by change ¬ after_.val < at_.val at more; omega) ge le size moved

/-- `shift_groups` keeps the groups before the ones replaced, and puts those after them where
`count` parts end. -/
private theorem flight_shift_groups_total {runs : Slice assemble.Run}
    {head capacity len after_ count removed : Usize} (hhead : head.val < capacity.val)
    (room : 2 * capacity.val ≤ runs.length) (fits : len.val ≤ capacity.val)
    (hafter : after_.val ≤ len.val) (hremoved : removed.val ≤ after_.val)
    (new_fits : len.val - removed.val + count.val ≤ capacity.val) :
    ∃ runs' : Slice assemble.Run,
      flight.shift_groups runs head capacity len after_ count removed = ok runs' ∧
      runs'.length = runs.length ∧
      (ringOf runs' head.val capacity.val).take (after_.val - removed.val) =
        (ringOf runs head.val capacity.val).take (after_.val - removed.val) ∧
      ((ringOf runs' head.val capacity.val).drop (after_.val - removed.val + count.val)).take
          (len.val - after_.val) =
        ((ringOf runs head.val capacity.val).drop after_.val).take (len.val - after_.val) := by
  suffices moved : ∃ runs' : Slice assemble.Run,
      ShiftGroupsRun runs head capacity len after_ count removed runs' ∧
      runs'.length = runs.length ∧
      (∀ k, k < after_.val - removed.val → (ringOf runs' head.val capacity.val)[k]? =
        (ringOf runs head.val capacity.val)[k]?) ∧
      (∀ k, k < len.val - after_.val →
        (ringOf runs' head.val capacity.val)[after_.val - removed.val + count.val + k]? =
          (ringOf runs head.val capacity.val)[after_.val + k]?) by
    obtain ⟨runs', run, size, front, back⟩ := moved
    refine ⟨runs', (flight_shift_groups_effect _ _ _ _ _ _ _ _).mpr run, size, ?_, ?_⟩
    · apply List.ext_getElem?
      intro k
      simp only [List.getElem?_take]
      split
      · next h => exact front k h
      · rfl
    · apply List.ext_getElem?
      intro k
      simp only [List.getElem?_take, List.getElem?_drop]
      split
      · next h => exact back k h
      · rfl
  by_cases fewer : count < removed
  · have lt : count.val < removed.val := fewer
    obtain ⟨shift, hshift, vshift⟩ := Library.sub_ok removed count (by omega)
    obtain ⟨runs', rounds, size, moved⟩ := shift_left_rounds (len := len) (after_ := after_)
      (shift := shift) hhead room fits (by omega) (by omega) _ (ringOf_length runs _ _) len.val
      after_ runs (by omega) (Nat.le_refl _) hafter rfl
      (fun k hk => by rw [ite_eq_right (by omega)])
    refine ⟨runs', .left fewer hshift rounds, size, fun k hk => ?_, fun k hk => ?_⟩
    · rw [moved k (by omega), ite_eq_right (by omega)]
    · rw [moved _ (by omega), ite_eq_left (by omega)]
      congr 1; omega
  · have ge : removed.val ≤ count.val := Nat.le_of_not_lt fewer
    by_cases more : count > removed
    · obtain ⟨shift, hshift, vshift⟩ := Library.sub_ok count removed ge
      obtain ⟨runs', rounds, size, moved⟩ := shift_right_rounds (len := len) (after_ := after_)
        (shift := shift) hhead room (by omega) _ (ringOf_length runs _ _) len.val
        len runs (by omega) hafter (Nat.le_refl _) rfl
        (fun k hk => by rw [ite_eq_left (by omega)])
      refine ⟨runs', .right fewer more hshift rounds, size, fun k hk => ?_, fun k hk => ?_⟩
      · rw [moved k (by omega), ite_eq_left (by omega)]
      · rw [moved _ (by omega), ite_eq_right (by omega)]
        congr 1; omega
    · have same : count.val = removed.val := by
        change ¬ removed.val < count.val at more; omega
      refine ⟨runs, .same fewer more, rfl, fun _ _ => rfl, fun k _ => ?_⟩
      congr 1; omega

/-- `write_parts` puts the non-empty parts in the ring from `first` on. -/
private theorem flight_write_parts_total {runs : Slice assemble.Run} {head capacity first : Usize}
    {parts : Slice flight.PacketRun} (hhead : head.val < capacity.val)
    (room : 2 * capacity.val ≤ runs.length)
    (fits : first.val + (nonEmptyParts parts.val).length ≤ capacity.val) :
    ∃ runs' : Slice assemble.Run,
      flight.write_parts runs head capacity first parts = ok runs' ∧ runs'.length = runs.length ∧
      ringOf runs' head.val capacity.val =
        (ringOf runs head.val capacity.val).take first.val ++ nonEmptyParts parts.val ++
          (ringOf runs head.val capacity.val).drop
            (first.val + (nonEmptyParts parts.val).length) := by
  have small := usize_le_max (Slice.len parts)
  have size0 : (Slice.len parts).val = parts.val.length := by simp [Slice.len]
  suffices rounds : ∀ (d : Nat) (j at_ : Usize) (runs1 : Slice assemble.Run),
      parts.val.length - j.val ≤ d → runs1.length = runs.length →
      at_.val + (nonEmptyParts (parts.val.drop j.val)).length ≤ capacity.val →
      ∃ (runs' : Slice assemble.Run) (at' : Usize),
        Loop.LoopFold (Slice.len parts) (WritePartsStep head capacity parts) j (runs1, at_)
          (runs', at') ∧ runs'.length = runs.length ∧
        ringOf runs' head.val capacity.val =
          (ringOf runs1 head.val capacity.val).take at_.val ++
            nonEmptyParts (parts.val.drop j.val) ++
            (ringOf runs1 head.val capacity.val).drop
              (at_.val + (nonEmptyParts (parts.val.drop j.val)).length) by
    obtain ⟨runs', at', run, size, ring⟩ := rounds parts.val.length 0#usize first runs (by simp) rfl
      (by simpa using fits)
    exact ⟨runs', (flight_write_parts_effect _ _ _ _ _ _).mpr ⟨at', run⟩, size, by simpa using ring⟩
  intro d
  induction d with
  | zero =>
    intro j at_ runs1 hd size _
    have ended : parts.val.drop j.val = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨runs1, at_, .done (show ¬ j.val < (Slice.len parts).val by omega), size,
      by simp [ended, nonEmptyParts]⟩
  | succ d ih =>
    intro j at_ runs1 hd size fits1
    by_cases more : j < Slice.len parts
    · have lt : j.val < parts.val.length := size0 ▸ more
      obtain ⟨part, hread, vpart⟩ := Library.ok_of_spec (Slice.index_usize_spec parts j lt)
      obtain ⟨next, hnext, vnext⟩ := Library.usize_add_ok j 1#usize (by simp; omega)
      have vnext' : next.val = j.val + 1 := by simpa using vnext
      have split : parts.val.drop j.val = part :: parts.val.drop next.val := by
        rw [vnext', List.drop_eq_getElem_cons lt, vpart]
      by_cases some_part : part.start < part.end
      · have here : nonEmptyParts (parts.val.drop j.val) =
            part :: nonEmptyParts (parts.val.drop next.val) := by
          rw [split]; simp [nonEmptyParts, show part.start.val < part.end.val from some_part]
        rw [here, List.length_cons] at fits1
        have bound := usize_le_max capacity
        obtain ⟨place, runs2, hplace, hstore, size2, ring2⟩ := ring_store (runs := runs1)
          (offset := at_) part hhead (by omega) (by omega)
        obtain ⟨at1, hat1, vat1⟩ := Library.usize_add_ok at_ 1#usize (by simp; omega)
        have vat1' : at1.val = at_.val + 1 := by simpa using vat1
        obtain ⟨runs', at', run, size', ring⟩ := ih next at1 runs2 (by omega) (size2.trans size)
          (by omega)
        refine ⟨runs', at', .step more (.write hread some_part hplace hstore hat1) hnext run,
          size', ?_⟩
        rw [ring, here, ring2, vat1', List.take_succ_eq_append_getElem (by simp; omega),
          List.getElem_set_self, List.take_set_of_le (Nat.le_refl _), List.drop_set,
          ite_eq_left (by omega), List.length_cons]
        simp [Nat.add_assoc, Nat.add_comm 1]
      · have here : nonEmptyParts (parts.val.drop j.val) = nonEmptyParts (parts.val.drop next.val) := by
          rw [split]; simp [nonEmptyParts, show ¬ part.start.val < part.end.val from some_part]
        rw [here] at fits1 ⊢
        obtain ⟨runs', at', run, rest⟩ := ih next at_ runs1 (by omega) size fits1
        exact ⟨runs', at', .step more (.skip hread some_part) hnext run, rest⟩
    · exact ih j at_ runs1 (by change ¬ j.val < (Slice.len parts).val at more; omega) size fits1

/-- How every group of `f'` after `replace_groups` originates from `f` or `parts`, or else
`replace_groups` had no place for them and cleared both groups and retry. -/
def ReplaceGroupsOrigin {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (f f' : flight.Flight E)
    (first after_ : Usize) (parts : Slice flight.PacketRun) : Prop :=
  (f'.len.val = 0 ∧ f'.retry_end = 0#u64 ∧ f'.pending_packet_end = 0#u64) ∨
  (f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
   f'.pending_packet_end = f.pending_packet_end ∧
   ∀ i, i < f'.len.val →
     (∃ k, (k < first.val ∨ (after_.val ≤ k ∧ k < f.len.val)) ∧
       flightRunAt lw f' i = flightRunAt lw f k) ∨
     flightRunAt lw f' i ∈ nonEmptyParts parts.val)

section
variable {E : Type _}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {lw : PoolProofs.Lawful eR eM}

/-- The numbers of a group by its origin. -/
theorem replaced_numbers {f f' : flight.Flight E} {first after_ : Usize}
    {parts : Slice flight.PacketRun} {i : Nat}
    (h : (∃ k, (k < first.val ∨ (after_.val ≤ k ∧ k < f.len.val)) ∧
        flightRunAt lw f' i = flightRunAt lw f k) ∨
      flightRunAt lw f' i ∈ nonEmptyParts parts.val) :
    (∃ k, (k < first.val ∨ (after_.val ≤ k ∧ k < f.len.val)) ∧
      (flightGroupAt lw f k).1 ≤ (flightGroupAt lw f' i).1 ∧
      (flightGroupAt lw f' i).2.1 = (flightGroupAt lw f k).2.1 ∧
      (flightGroupAt lw f' i).2.2 = (flightGroupAt lw f k).2.2) ∨
    (∃ p ∈ nonEmptyParts parts.val, p.start.val ≤ (flightGroupAt lw f' i).1 ∧
      (flightGroupAt lw f' i).2.1 = p.end.val ∧ (flightGroupAt lw f' i).2.2 = p.packet_len.val) :=
  h.imp (fun ⟨k, side, same⟩ => ⟨k, side, by simp only [flightGroupAt, same, Nat.le_refl, and_self]⟩)
    fun part => ⟨_, part, Nat.le_refl _, rfl, rfl⟩

/-- `tail` at its place among the runs. -/
private theorem spill_runs {f : flight.Flight E} {arena : E} (is_some : f.arena = some arena)
    (hhead : f.head.val < f.capacity.val) (room : 2 * f.capacity.val ≤ (lw.view arena).length)
    (fits : f.len.val ≤ f.capacity.val) :
    ∃ runs, SpillRuns f (lw.view arena) runs ∧ runs.length = (lw.view arena).length ∧
      flightGroups lw f = (ringOf runs f.head.val f.capacity.val).take f.len.val := by
  by_cases none : f.len = 0#usize
  · exact ⟨_, .skip none, rfl, by simp [flightGroups, none]⟩
  · have pos : 0 < f.len.val := Nat.pos_of_ne_zero fun zero => none (UScalar.eq_of_val_eq zero)
    obtain ⟨lastOff, hsub, vsub⟩ := Library.sub_ok f.len 1#usize (by simp; omega)
    have vsub' : lastOff.val = f.len.val - 1 := by simpa using vsub
    obtain ⟨last, runs, hlast, hstore, size, ring⟩ := ring_store (runs := lw.view arena)
      (offset := lastOff) f.tail hhead room (by omega)
    exact ⟨runs, .write none hsub hlast hstore, size, by
      rw [flightGroups_spilled is_some fits, ring, vsub']⟩

/-- The last of the `newLen` groups taken out into `tail`. -/
private theorem reload_tail {f : flight.Flight E} {arena : E} (is_some : f.arena = some arena)
    (half : f.capacity.val = (lw.view arena).length / 2) (hhead : f.head.val < f.capacity.val)
    (newLen : Usize) (fits : newLen.val ≤ f.capacity.val) :
    ∃ f', ReloadTail f (lw.view arena) newLen f' ∧ FlightCapWf lw f' ∧
      (f'.len.val = 0 → f'.tail.packet_len.val = 0) ∧ f'.arena = f.arena ∧
      f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
      f'.pending_packet_end = f.pending_packet_end ∧
      flightGroups lw f' =
        (ringOf (lw.view arena) f.head.val f.capacity.val).take newLen.val := by
  by_cases none : newLen = 0#usize
  · exact ⟨_, .empty none, .of_room is_some half hhead (by simp), fun _ => rfl, rfl, rfl, rfl, rfl,
      by simp [flightGroups, none]⟩
  · have pos : 0 < newLen.val := Nat.pos_of_ne_zero fun zero => none (UScalar.eq_of_val_eq zero)
    obtain ⟨lastOff, hsub, vsub⟩ := Library.sub_ok newLen 1#usize (by simp; omega)
    have vsub' : lastOff.val = newLen.val - 1 := by simpa using vsub
    obtain ⟨last, hlast, hload⟩ := ring_load (runs := lw.view arena) (offset := lastOff) hhead
      (by omega) (by omega)
    refine ⟨_, .last none hsub hlast hload, .of_room is_some half hhead fits,
      fun zero => by dsimp only at zero; omega, rfl, rfl, rfl, rfl, ?_⟩
    refine (flightGroups_spilled (f := { f with len := newLen, tail := _ }) is_some fits).trans ?_
    simp only [← vsub', List.set_getElem_self]

/-- The parts in the place of the groups `first..after_`, where they have one. -/
theorem replace_written {f : flight.Flight E} {arena : E} (is_some : f.arena = some arena)
    (half : f.capacity.val = (lw.view arena).length / 2) (hhead : f.head.val < f.capacity.val)
    (fits : f.len.val ≤ f.capacity.val) {first after_ count removed base room : Usize}
    {parts : Slice flight.PacketRun} (vcount : count.val = (nonEmptyParts parts.val).length)
    (hafter : after_.val ≤ f.len.val) (vafter : after_.val = first.val + removed.val)
    (vbase : base.val = f.len.val - removed.val) (vroom : room.val = f.capacity.val - base.val) :
    ∃ f', ReplaceWritten eM f first after_ count removed base room parts f' ∧
      FlightCapWf lw f' ∧ (f'.len.val = 0 → f'.tail.packet_len.val = 0) ∧
      1 < (lw.view arena).length ∧ (∃ arena', f'.arena = some arena' ∧
        (lw.view arena').length = (lw.view arena).length) ∧
      ((count > room ∧ f'.len.val = 0 ∧ f'.retry_end = 0#u64 ∧ f'.pending_packet_end = 0#u64) ∨
        (f'.retry_at = f.retry_at ∧ f'.retry_end = f.retry_end ∧
          f'.pending_packet_end = f.pending_packet_end ∧
          flightGroups lw f' = (flightGroups lw f).take first.val ++ nonEmptyParts parts.val ++
            (flightGroups lw f).drop after_.val)) := by
  have some_place : 1 < (lw.view arena).length := by omega
  by_cases over : count > room
  · exact ⟨_, .overflow over, .of_room is_some half hhead (by simp), fun _ => rfl, some_place,
      ⟨arena, is_some, rfl⟩, Or.inl ⟨over, rfl, rfl, rfl⟩⟩
  · have enough : count.val ≤ room.val := Nat.le_of_not_lt over
    have bound := usize_le_max f.capacity
    obtain ⟨newLen, hnew, vnew⟩ := Library.usize_add_ok base count (by omega)
    obtain ⟨back, hmut, hback⟩ := lw.as_mut arena
    obtain ⟨runs1, spill, size1, groups⟩ := spill_runs (lw := lw) is_some hhead (by omega) fits
    obtain ⟨runs2, hshift, size2, front, behind⟩ := flight_shift_groups_total (runs := runs1)
      (len := f.len) (after_ := after_) (count := count) (removed := removed) hhead (by omega) fits
      hafter (by omega) (by omega)
    obtain ⟨runs3, hwrite, size3, ring3⟩ := flight_write_parts_total (runs := runs2)
      (first := first) (parts := parts) hhead (by omega) (by omega)
    have view3 := hback runs3 (by omega)
    obtain ⟨f', reload, cap', empty', arena', at', end', pend', groups'⟩ :=
      reload_tail (lw := lw) (f := { f with arena := some (back runs3) }) (arena := back runs3) rfl
        (by dsimp only; rw [view3]; omega) hhead newLen (by dsimp only; omega)
    rw [view3] at reload groups'
    refine ⟨f', .written over hnew is_some hmut spill hshift hwrite reload, cap', empty', some_place,
      ⟨_, arena', by rw [view3]; omega⟩, Or.inr ⟨at', end', pend', ?_⟩⟩
    have vfirst : after_.val - removed.val = first.val := by omega
    rw [vfirst] at front behind
    have long : ((ringOf runs2 f.head.val f.capacity.val).take first.val ++
        nonEmptyParts parts.val).length = first.val + count.val := by simp; omega
    rw [groups', ring3, groups, List.take_append, long,
      List.take_of_length_le (by omega), front, List.take_take, Nat.min_eq_left (by omega),
      ← vcount, show newLen.val - (first.val + count.val) = f.len.val - after_.val by omega, behind,
      List.drop_take]

/-- `after` is `before` without some groups outside `first..after_`: `gone` of them were before
`first`. -/
private structure Freed (lw : PoolProofs.Lawful eR eM) (before after : flight.Flight E)
    (first after_ gone : Nat) : Prop where
  arena : ∀ a, before.arena = some a → ∃ a', after.arena = some a' ∧
    (lw.view a').length = (lw.view a).length
  len : after.len.val ≤ before.len.val
  head : after.head = before.head
  capacity : after.capacity = before.capacity
  retry_at : after.retry_at = before.retry_at
  retry_end : after.retry_end = before.retry_end
  pending : after.pending_packet_end = before.pending_packet_end
  kept : KeptOf first after_ gone (flightGroups lw before) (flightGroups lw after)

private theorem free_room {f : flight.Flight E} {arena : E} {first after_ size : Usize}
    {end_ : Result Usize} (small : U64) (is_some : f.arena = some arena)
    (half : f.capacity.val = (lw.view arena).length / 2) (hhead : f.head.val < f.capacity.val)
    (fits : f.len.val ≤ f.capacity.val) (order : first.val ≤ after_.val)
    (inside : after_.val ≤ f.len.val) (hend : end_ = ok after_)
    (some_group : f.capacity.val < size.val → 0 < f.len.val) :
    ∃ (f' : flight.Flight E) (first' : Usize) (gone : Nat),
      FreeRoom eR eM f first end_ size small (f', first') ∧ first'.val + gone = first.val ∧
      Freed lw f f' first.val after_.val gone := by
  by_cases over : size > f.capacity
  · have gt : f.capacity.val < size.val := over
    obtain ⟨excess, hexcess, _⟩ := Library.sub_ok size f.capacity (by omega)
    obtain ⟨before, len, arena', tail, hdrop, size', less, kept⟩ :=
      flight_drop_small_total (eR := eR) (eM := eM) is_some half hhead (some_group gt) fits excess
        first after_ small order
    have count := kept
    obtain ⟨_, _, _, _, _, count⟩ := count
    rw [flightGroups_length] at count
    obtain ⟨first', hfirst, vfirst⟩ := Library.sub_ok first before (by omega)
    exact ⟨_, first', before.val, .drop over hexcess hend hdrop hfirst, by omega,
      fun a same => ⟨arena', rfl, by rw [size', Option.some.inj (is_some.symm.trans same)]⟩,
      less, rfl, rfl, rfl, rfl, rfl, kept⟩
  · exact ⟨f, first, 0, .keep over, rfl, fun a same => ⟨a, same, rfl⟩, le_rfl, rfl, rfl, rfl, rfl, rfl,
      .refl order _⟩

theorem flight_replace_groups_total {f : flight.Flight E} {iss una maxBound textBound : Nat}
    (hwf : FlightWf lw f iss una maxBound textBound) (some_place : f.capacity ≠ 0#usize)
    (half : ∀ a, f.arena = some a → f.capacity.val = (lw.view a).length / 2)
    (first after_ : Usize) (parts : Slice flight.PacketRun)
    (hfa : first.val ≤ after_.val) (haf : after_.val ≤ f.len.val)
    (few : parts.val.length ≤ 5)
    (alone : first = after_ → (nonEmptyParts parts.val).length ≤ 1)
    (hparts_wf : ∀ p ∈ nonEmptyParts parts.val,
      PacketGroupWf (p.start.val, p.end.val, p.packet_len.val) maxBound textBound)
    (hparts_sorted : (nonEmptyParts parts.val).Pairwise (fun a b => a.end.val ≤ b.start.val))
    (hparts_iss : ∀ p ∈ nonEmptyParts parts.val, iss < p.start.val)
    (hleft : ∀ i p, i < first.val → p ∈ nonEmptyParts parts.val →
      (flightGroupAt lw f i).2.1 ≤ p.start.val)
    (hright : ∀ j p, after_.val ≤ j → j < f.len.val → p ∈ nonEmptyParts parts.val →
      p.end.val ≤ (flightGroupAt lw f j).1) :
    ∃ f' : flight.Flight E,
      flight.Flight.replace_groups eR eM f first after_ parts = ok f' ∧
      FlightWf lw f' iss una maxBound textBound ∧
      ReplaceGroupsOrigin lw f f' first after_ parts := by
  have pos : 0 < f.capacity.val :=
    Nat.pos_of_ne_zero fun zero => some_place (UScalar.eq_of_val_eq zero)
  have fits := hwf.cap.len_le_cap
  obtain ⟨arena, is_some, hhead⟩ : ∃ a, f.arena = some a ∧ f.head.val < f.capacity.val := by
    have cap := hwf.cap.cap_ok
    cases ha : f.arena with
    | none => rw [ha] at cap; omega
    | some a =>
      rw [ha] at cap
      refine ⟨a, rfl, ?_⟩
      rcases cap with ⟨_, zero, _⟩ | ⟨_, _, room⟩
      · omega
      · exact (room pos).1
  have half' := half arena is_some
  have wide : (lw.view arena).length ≤ Usize.max := by scalar_tac
  have large : 5 ≤ Usize.max / 2 := by scalar_tac
  obtain ⟨count, hcount, vcount⟩ := flight_count_non_empty_total parts
  have alone' : first.val = after_.val → count.val ≤ 1 := fun same =>
    vcount ▸ alone (UScalar.eq_of_val_eq same)
  have few' : count.val ≤ 5 := vcount ▸ (List.length_filter_le _ _).trans few
  obtain ⟨removed, hremoved, vremoved⟩ := Library.sub_ok after_ first hfa
  obtain ⟨rest, hrest, vrest⟩ := Library.sub_ok f.len removed (by omega)
  obtain ⟨size, hsize, vsize⟩ := Library.usize_add_ok rest count (by omega)
  have bound := usize_le_max f.capacity
  obtain ⟨f1, first1, gone, free, vfirst1, freed⟩ := free_room (eR := eR) (eM := eM) (size := size)
    16#u64 is_some half' hhead fits hfa haf rfl (by omega)
  obtain ⟨arena1, is_some1, size1⟩ := freed.arena arena is_some
  have mid : (((flightGroups lw f).take after_.val).drop first.val).length = removed.val := by
    simp; omega
  have len1 : first1.val + removed.val ≤ f1.len.val := by
    obtain ⟨low, high, _, _, groups, count⟩ := freed.kept
    have := congrArg List.length groups
    simp only [flightGroups_length, List.length_append, mid] at this count
    omega
  have fits1 := freed.len
  obtain ⟨end1, hend1, vend1⟩ := Library.usize_add_ok first1 removed (by omega)
  obtain ⟨rest1, hrest1, vrest1⟩ := Library.sub_ok f1.len removed (by omega)
  obtain ⟨more, hmore, vmore⟩ := Library.usize_add_ok rest1 count (by omega)
  obtain ⟨f2, first2, gone2, free2, vfirst2, freed2⟩ := free_room (eR := eR) (eM := eM) (first := first1)
    (size := more) 500#u64 is_some1 (by rw [freed.capacity, size1]; exact half')
    (by rw [freed.head, freed.capacity]; exact hhead) (by rw [freed.capacity]; omega)
    (by omega) (by omega) hend1 (by rw [freed.capacity]; omega)
  obtain ⟨arena2, is_some2, size2⟩ := freed2.arena arena1 is_some1
  obtain ⟨low, high, hlow, hhigh, groups2, count2⟩ := freed.kept.trans hfa (by simpa using haf)
    (by convert freed2.kept using 1 <;> omega)
  have vlow : low.length = first2.val := by rw [flightGroups_length] at count2; omega
  have len2 : f2.len.val = first2.val + removed.val + high.length := by
    have := congrArg List.length groups2
    simpa only [flightGroups_length, List.length_append, vlow, mid] using this
  have cap2 := freed2.capacity.trans freed.capacity
  have fits2 := freed2.len
  have end2 := freed2.retry_end.trans freed.retry_end
  obtain ⟨after1, hafter1, vafter1⟩ := Library.usize_add_ok first2 removed (by omega)
  obtain ⟨base, hbase, vbase⟩ := Library.sub_ok f2.len removed (by omega)
  obtain ⟨room, hroom, vroom⟩ := Library.sub_ok f2.capacity base (by rw [cap2]; omega)
  obtain ⟨f', written, cap', empty', wide', ⟨arena', is_some', size'⟩, result⟩ :=
    replace_written (eM := eM) (parts := parts) is_some2 (by rw [cap2, size2, size1]; exact half')
      (by rw [freed2.head, freed.head, cap2]; exact hhead) (by rw [cap2]; omega) vcount (by omega) vafter1
      vbase vroom
  have stores : FlightStoresFin lw f' := by
    simp only [FlightStoresFin, is_some']; omega
  refine ⟨f', (flight_replace_groups_effect eR eM f first after_ parts f').mpr
    ⟨hcount, hremoved, hrest, hsize, free, hrest1, hmore, free2, hafter1, hbase, hroom, written⟩, ?_⟩
  rcases result with ⟨_, cleared⟩ | ⟨at', end', pend', groups'⟩
  · have none : flightGroups lw f' = [] := List.length_eq_zero_iff.mp (by simpa using cleared.1)
    exact ⟨.of_groups cap' empty' (by simp [none]) (by simp [none]) (by rw [cleared.2.1]; simp)
      (by rw [cleared.2.1]; simp) (fun _ => stores), Or.inl cleared⟩
  · have before : (low ++ ((flightGroups lw f).take after_.val).drop first.val ++ high).take
        first2.val = low := by
      rw [List.append_assoc, ← vlow, List.take_left]
    have behind : (low ++ ((flightGroups lw f).take after_.val).drop first.val ++ high).drop
        after1.val = high := by
      rw [show after1.val =
        (low ++ ((flightGroups lw f).take after_.val).drop first.val).length by
          rw [List.length_append, vlow, mid, vafter1], List.drop_left]
    rw [groups2, before, behind] at groups'
    have fromLow {g : flight.PacketRun} (h : g ∈ low) :
        ∃ k, k < first.val ∧ flightRunAt lw f k = g := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hlow.subset h)
      exact ⟨k, by simp at hk; omega, by simp [flightGroups]⟩
    have fromHigh {g : flight.PacketRun} (h : g ∈ high) :
        ∃ k, after_.val ≤ k ∧ k < f.len.val ∧ flightRunAt lw f k = g := by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hhigh.subset h)
      exact ⟨after_.val + k, by omega, by simp at hk; omega, by simp [flightGroups]⟩
    refine ⟨.of_groups cap' empty' (fun g h => ?_) ?_ (by rw [end', end2]; exact hwf.retry_end_le)
      (by rw [end', end2]; exact hwf.retry_after_syn) (fun _ => stores),
      Or.inr ⟨at'.trans (freed2.retry_at.trans freed.retry_at), end'.trans end2,
        pend'.trans (freed2.pending.trans freed.pending), fun i hi => ?_⟩⟩
    · rw [groups', List.mem_append, List.mem_append] at h
      rcases h with (old | new) | old
      · obtain ⟨k, hk, rfl⟩ := fromLow old
        exact ⟨hwf.groups_wf k (by omega), hwf.groups_past_iss k (by omega)⟩
      · exact ⟨hparts_wf g new, hparts_iss g new⟩
      · obtain ⟨k, _, hk, rfl⟩ := fromHigh old
        exact ⟨hwf.groups_wf k hk, hwf.groups_past_iss k hk⟩
    · rw [groups']
      refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
        ⟨(hwf.ordered.sublist (List.take_sublist _ _)).sublist hlow, hparts_sorted, ?_⟩,
        (hwf.ordered.sublist (List.drop_sublist _ _)).sublist hhigh, ?_⟩
      · intro g old p new
        obtain ⟨k, hk, rfl⟩ := fromLow old
        exact hleft k p hk new
      · intro g h g' old'
        obtain ⟨j, hj, hj', rfl⟩ := fromHigh old'
        rcases List.mem_append.mp h with old | new
        · obtain ⟨k, hk, rfl⟩ := fromLow old
          exact hwf.groups_sorted k j (by omega) hj'
        · exact hright j g hj hj' new
    · have h : flightRunAt lw f' i ∈ flightGroups lw f' := mem_flightGroups.mpr ⟨i, hi, rfl⟩
      rw [groups', List.mem_append, List.mem_append] at h
      rcases h with (old | new) | old
      · obtain ⟨k, hk, same⟩ := fromLow old
        exact Or.inl ⟨k, Or.inl hk, same.symm⟩
      · exact Or.inr new
      · obtain ⟨k, ge, hk, same⟩ := fromHigh old
        exact Or.inl ⟨k, Or.inr ⟨ge, hk⟩, same.symm⟩

end

/-- Parts ordered where both are non-empty stay ordered once the empty ones are dropped. -/
theorem pairwise_nonEmptyParts {L : List flight.PacketRun}
    (h : L.Pairwise (fun a b => a.start.val < a.end.val → b.start.val < b.end.val → a.end.val ≤ b.start.val)) :
    (nonEmptyParts L).Pairwise (fun a b => a.end.val ≤ b.start.val) := by
  induction L with
  | nil => simp [nonEmptyParts]
  | cons x xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hhead, htail⟩
    simp only [nonEmptyParts, List.filter_cons]
    split
    · rename_i hx
      have hxv : x.start.val < x.end.val := of_decide_eq_true hx
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htail⟩
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      exact hhead y hy.1 hxv hy.2
    · exact ih htail

end TcpLayerFlight
