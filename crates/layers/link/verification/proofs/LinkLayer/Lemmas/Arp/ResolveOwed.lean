import LinkLayer.Effect.Discovery.ResolveOwedNa
import LinkLayer.Lemmas.Arp.AnycastOver
import LinkLayer.Lemmas.Arp.SweepOwed
import LinkLayer.Lemmas.Nd.Core.Schedule

/-! # What `resolve_owed_na` leaves in the ring of frames owed

On a link whose tables are arrays the call always returns, and it adds no frame. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkEffect

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

variable {now : U64} {destination : U128} {link : Std.Array U8 6#usize} {s s' : lm.State} {k : Usize}

/-- A frame written in place `k` replaces the one there, and no other. -/
theorem owedRing_write {item new : Owed} {place : Usize} {ring written : Slice Owed}
    {put : Slice Owed → Std.Array Owed 8#usize} (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8)
    (at_ : OwedAt lm.mem 8#usize s k item) (ringAt : ring_at s.owed_start k 8#usize = ok place)
    (read : lm.mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed = ok (ring, put))
    (set : Slice.update ring place new = ok written) :
    owedRing { s with owed := put written } =
      (owedRing s).take k.val ++ new :: (owedRing s).drop (k.val + 1) := by
  have inRing : k.val < s.owed_len.val := at_.here
  have eight : (8#usize).val = 8 := rfl
  obtain ⟨place', ringAt', placeVal⟩ := ring_at_spec s.owed_start k 8#usize start (by omega)
  obtain rfl := Library.ok_inj (ringAt.symm.trans ringAt')
  rw [eight] at placeVal
  rw [mem_owed_mut, array_as_mut_eq] at read
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj read
  obtain ⟨written', set', writtenVal⟩ := Library.ok_of_spec (Slice.update_spec s.owed.to_slice place new
    (by simp only [Slice.length, Array.val_to_slice, owed_len_8]; omega))
  obtain rfl := Library.ok_inj (set.symm.trans set')
  have val : written.val = s.owed.val.set ((s.owed_start.val + k.val) % 8) new := by
    rw [writtenVal, slice_set_val, Array.val_to_slice, placeVal]
  have length : k.val < (owedRing s).length := by rw [owedRing_length]; exact inRing
  change ringElems (arrayMutBack s.owed written).val s.owed_start.val s.owed_len.val 8 = _
  rw [arrayMutBack_val s.owed written (by rw [val, List.length_set, owed_len_8]; rfl), val,
    LinkLayerNdCore.ringElems_set_at _ _ _ _ _ _ (owed_len_8 s) start len inRing]
  exact List.set_eq_take_append_cons_drop.trans (ite_eq_left length)

/-- The bounds of the ring hold after the pass, and no more frames of a kind are owed when
the kind does not tell two ND frames apart. -/
theorem resolve_count (kind : Owed → Bool) (alike : ∀ a b, kind (.Nd a) = kind (.Nd b))
    (pass : ResolveOwed lm.mem now destination link 8#usize s k s') :
    s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
      s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
        (owedRing s').countP kind ≤ (owedRing s).countP kind := by
  induction pass with
  | past _ => exact fun start _ => ⟨start, le_refl _, le_refl _⟩
  | other _ _ _ _ ih => exact ih
  | @drop s popped s' k out taken at_ _ _ pop _ ih =>
    intro start len
    obtain ⟨_, _, post⟩ := pop_owed_spec s k start len at_.here
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (pop.symm.trans post.run)
    have fewer := post.owed_len_dec
    obtain ⟨start', len', count⟩ := ih post.owed_start_lt (by omega)
    refine ⟨start', by omega, count.trans ?_⟩
    change (ringElems popped.owed.val _ _ 8).countP kind ≤ (ringElems s.owed.val _ _ 8).countP kind
    rw [post.ring]
    conv_rhs => rw [post.split]
    exact ((List.Sublist.refl _).append (List.sublist_cons_self _ _)).countP_le
  | @write _ _ _ _ _ out _ _ _ at_ _ _ ringAt read set _ _ ih =>
    intro start len
    obtain ⟨start', len', count⟩ := ih start len
    refine ⟨start', len', count.trans (le_of_eq ?_)⟩
    rw [owedRing_write start len at_ ringAt read set]
    conv_rhs => rw [owedAt_split start len at_]
    simp only [List.countP_append, List.countP_cons]
    rw [alike { out with «to» := link } out]

/-- The pass ends. -/
theorem resolve_total : ∀ (n : Nat) (s : lm.State) (k : Usize), s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
    s.owed_len.val - k.val ≤ n → ∃ s', ResolveOwed lm.mem now destination link 8#usize s k s' := by
  intro n
  induction n with
  | zero => exact fun s k _ _ left => ⟨s, .past (by scalar_tac)⟩
  | succ n ih =>
    intro s k start len left
    by_cases more : k < s.owed_len
    · have inRing : k.val < s.owed_len.val := more
      obtain ⟨item, at_⟩ := owedAt_exists start len more
      obtain ⟨next, step, nextVal⟩ := Library.usize_add_ok k 1#usize (by scalar_tac)
      have one : (1#usize).val = 1 := rfl
      by_cases here : ∃ out, item = .Nd out ∧ out.destination = destination
      · obtain ⟨out, rfl, here⟩ := here
        obtain ⟨over, test⟩ := anycastOver_total lm.mem now s (.Nd out)
        cases over with
        | true =>
          obtain ⟨_, popped, post⟩ := pop_owed_spec s k start len inRing
          have fewer := post.owed_len_dec
          obtain ⟨s', rest⟩ := ih popped k post.owed_start_lt (by omega) (by omega)
          exact ⟨s', .drop at_ here test post.run rest⟩
        | false =>
          have eight : (8#usize).val = 8 := rfl
          obtain ⟨place, ringAt, placeVal⟩ := ring_at_spec s.owed_start k 8#usize start (by omega)
          rw [eight] at placeVal
          obtain ⟨written, set, -⟩ := Library.ok_of_spec (Slice.update_spec s.owed.to_slice place
            (.Nd { out with «to» := link }) (by simp only [Slice.length, Array.val_to_slice, owed_len_8]; omega))
          obtain ⟨s', rest⟩ := ih { s with owed := arrayMutBack s.owed written } next start len
            (by dsimp only; omega)
          exact ⟨s', .write at_ here test ringAt (array_as_mut_eq _) set step rest⟩
      · obtain ⟨s', rest⟩ := ih s next start len (by omega)
        exact ⟨s', .other at_ (fun out same dest => here ⟨out, same, dest⟩) step rest⟩
    · exact ⟨s, .past more⟩

/-- `resolve_owed_na` returns. -/
theorem resolve_owed_na_total (s : lm.State) (now : U64) (destination : U128) (en : nd.Entry)
    (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8) :
    ∃ s', discovery.Link.resolve_owed_na lm.mem s now destination en = ok s' := by
  by_cases skips : ResolveSkips s destination en
  · exact ⟨s, resolve_owed_na_skip lm.mem now skips⟩
  · obtain ⟨s', pass⟩ := resolve_total (now := now) (destination := destination) (link := en.link) _ s 0#usize
      start len (le_refl _)
    exact ⟨s', (resolve_owed_na_effect lm.mem s now destination en s').mpr
      (.inr ⟨skips, _, mem_owed_ref _, by rw [owed_slice_len]; exact pass⟩)⟩

/-- What it leaves in the ring: the bounds, and no more frames of a kind that has every ND frame or none. -/
theorem resolve_owed_na_count (kind : Owed → Bool) (alike : ∀ a b, kind (.Nd a) = kind (.Nd b)) {en : nd.Entry}
    (run : discovery.Link.resolve_owed_na lm.mem s now destination en = ok s') (start : s.owed_start.val < 8)
    (len : s.owed_len.val ≤ 8) :
    s'.owed_start.val < 8 ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      (owedRing s').countP kind ≤ (owedRing s).countP kind := by
  rcases (resolve_owed_na_effect lm.mem s now destination en s').mp run with ⟨_, rfl⟩ | ⟨_, ring, read, pass⟩
  · exact ⟨start, le_refl _, le_refl _⟩
  · obtain rfl := Library.ok_inj ((mem_owed_ref _).symm.trans read)
    rw [owed_slice_len] at pass
    exact resolve_count kind alike pass start len

end LinkLayerArp
