import SshEngine.Window.Wire

/-! # A sound account bounds what the client may send -/

open Aeneas Aeneas.Std
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window.Account

variable {B N : Type} {read : B → Slice U8} {acc : Account} {n : U32}
  {done ins outs : List (types.Msg B N)}

/-- The account holds everything that was sent, and what it holds of the client
is what the client sent, or less. -/
structure Covers (acc : Account) (read : B → Slice U8)
    (done ins outs : List (types.Msg B N)) : Prop where
  said : (outs.filterMap say).Sublist acc.said
  opened : (outs.filterMap opening).Sublist acc.opened
  less : done.Sublist ins
  heard : acc.heard = done.filterMap (hear read)
  taken : acc.taken = done.filterMap takes

theorem newest_sublist {xs ys : List Opened} (h : xs.Sublist ys) (same : times n ys ≤ times n xs) :
    newest n xs = newest n ys := by
  rw [times, times, List.countP_eq_length_filter, List.countP_eq_length_filter] at same
  rw [newest, newest, (h.filter _).eq_of_length_le same]

variable {mine theirs window : U32}

/-- The server knows the channel that the packets show. Its number for the client
is the one in the packets, or it has yet to process a use of that. -/
theorem Sound.known (h : acc.Sound) (cover : acc.Covers read done ins outs)
    (shown : Open mine theirs window ins outs) :
    acc.told mine ∧ window = acc.size ∧
    ended mine acc.heard = ended mine (ins.filterMap (hear read)) ∧
    ((acc.chans mine.val).any (·.peer = theirs) ∨
      acc.taken.count theirs < (openings theirs ins).length) := by
  obtain ⟨joined, unclosed, _⟩ := shown
  rw [← ended_filterMap (hear_ends (read := read)), openings_length] at unclosed
  have opened : times mine (outs.filterMap opening) ≤ times mine acc.opened :=
    cover.opened.countP_le
  have count := h.count mine
  have processed : ended mine acc.heard ≤ ended mine (ins.filterMap (hear read)) :=
    cover.heard ▸ (cover.less.filterMap _).count_le _
  have told : acc.told mine = true := by
    cases eq : acc.told mine <;> simp_all; omega
  rw [told, Bool.toNat_true] at count
  have cuts : ended mine acc.heard = ended mine (ins.filterMap (hear read)) := by omega
  have last := newest_sublist cover.opened (n := mine) (by omega)
  have place := of_told told
  rcases joined_newest (read := read) joined with confirmed | ⟨asked, late⟩
  · grind [Sound]
  · refine ⟨told, by grind [Sound], cuts, ?_⟩
    refine Classical.or_iff_not_imp_right.mpr fun all => ?_
    rw [cover.taken, ← opens_length] at all
    have := cover.heard ▸
      joins_of cover.less (cover.heard ▸ cuts) (Nat.le_of_not_lt all) late
    grind [Sound]

theorem Sound.bounded (h : acc.Sound) (cover : acc.Covers read done ins outs)
    {waiting : U32 → Nat} (waits : ∀ n, waiting n = ((acc.chans n.val).map (·.unread)).getD 0) :
    Bounded read acc.size waiting ins outs := by
  intro mine theirs window shown
  obtain ⟨told, rfl, cuts, known⟩ := h.known cover shown
  have once := shown.once
  rw [← ended_filterMap say_ends] at once
  have taken : acc.taken.count theirs ≤ (openings theirs ins).length := by
    rw [opens_length, cover.taken]
    exact (cover.less.filterMap _).count_le _
  have grants : granted theirs outs ≤ allowed theirs ((openings theirs ins).length - 1) acc.said := by
    rw [granted_eq, once]
    exact total_sublist (later_sublist cover.said)
  have spending : spent mine acc.heard ≤ used read mine ins := by
    rw [used_eq]
    exact spent_sublist (cover.heard ▸ cover.less.filterMap _) cuts
  rw [waits]
  have less := allowed_anti (n := theirs) (xs := acc.said)
    (Nat.sub_le_sub_right taken 1)
  have := of_told told
  grind [Sound, → UScalar.eq_of_val_eq]

end SshEngine.Window.Account
