import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::declined_sound`, the one place proofs read it

`declined_sound rows len now`: the declined rows a restart restores are
rows the server writes: `len` within the arena, none marked after the clock,
and no row's address held by an earlier row (`declined_row` over the rows
before it finds none).

Form: a check answering a `Bool`. `declined_sound_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- What `declined_sound` checks of declined row `k`. -/
structure DeclinedSoundRow (rows : Slice server.Declined) (now : U64) (k : Usize)
    (hk : k.val < rows.val.length) : Prop where
  marked : ¬ rows.val[k.val].at_s > now
  alone : server.table.declined_row rows k (num rows.val[k.val].address) = ok none

/-- The effect lemma of `table::declined_sound`. -/
theorem declined_sound_true (rows : Slice server.Declined) (len : Usize) (now : U64) :
    server.table.declined_sound rows len now = ok true ↔
      ∃ hlen : len.val ≤ rows.val.length,
        ∀ (k : Usize) (hk : k.val < len.val), DeclinedSoundRow rows now k (by omega) := by
  unfold server.table.declined_sound
  by_cases hgt : len > Slice.len rows
  · have hn : ¬ len.val ≤ rows.val.length := by
      have : (Slice.len rows).val < len.val := hgt
      have hl : (Slice.len rows).val = rows.val.length := by simp [Slice.len]
      omega
    simp only [hgt, ↓reduceIte]
    exact ⟨fun h => by simp at h, fun ⟨h, _⟩ => absurd h hn⟩
  · have hlen : len.val ≤ rows.val.length := by
      have : ¬ (Slice.len rows).val < len.val := hgt
      have hl : (Slice.len rows).val = rows.val.length := by simp [Slice.len]
      omega
    simp only [hgt, ↓reduceIte]
    have h := all_loop len.val (by have := rows.property; omega)
      (server.table.declined_sound_loop rows len now)
      (fun j hj => ∀ u : Usize, (hu : u.val = j) → DeclinedSoundRow rows now u (by omega))
      (by
        intro i z hi hz
        rw [server.table.declined_sound_loop]
        simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega),
          DhcpAddress.to_bits_eq, bind_ok, ite_false_true]
        constructor
        · rintro ⟨hat, h⟩
          rw [bind_ok_iff] at h
          obtain ⟨o, ho, h⟩ := h
          cases o with
          | some _ => simp at h
          | none =>
            simp only [hz, bind_ok] at h
            refine ⟨fun u hu => ?_, h⟩
            have hui : u = i := UScalar.eq_of_val_eq hu
            subst hui
            exact ⟨hat, ho⟩
        · rintro ⟨row, h⟩
          have r := row i rfl
          refine ⟨r.marked, ?_⟩
          rw [bind_ok_iff]
          refine ⟨none, r.alone, ?_⟩
          simp only [hz, bind_ok]
          exact h)
      (by
        intro i hi
        have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
        rw [server.table.declined_sound_loop]
        simp only [hn, ↓reduceIte])
      0#usize
    rw [h]
    constructor
    · intro hall
      exact ⟨hlen, fun k hk => hall k.val hk (Nat.zero_le _) k rfl⟩
    · rintro ⟨_, hall⟩ j hj _ u hu
      subst hu
      exact hall u hj

end DhcpServerEffect
