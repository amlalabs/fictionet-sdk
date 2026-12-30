import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::hold`, the one place proofs read it

`hold rows len offer`: the offers `drop_client_offers` keeps for the new
offer, then the offer written after them when the arena has room (the new
count), or the kept rows and no count when it has none.

Form: branching. `HoldRun` has one constructor per outcome and `hold_effect`
is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DhcpServerEffect

/-- How `hold` ends. -/
inductive HoldRun (rows : Slice server.Offer) (len : Usize) (offer : server.Offer) :
    Option Usize × Slice server.Offer → Prop
  /-- Room after the kept rows: the offer is written there. -/
  | room (kept : Usize) (rows1 : Slice server.Offer)
      (drop : server.table.drop_client_offers rows len offer.pool offer.key (num offer.address) =
        ok (kept, rows1))
      (hroom : kept.val < rows1.val.length) (n : Usize) (hn : n.val = kept.val + 1)
      (rows2 : Slice server.Offer) (hrows2 : rows2.val = rows1.val.set kept.val offer) :
      HoldRun rows len offer (some n, rows2)
  /-- No room: the kept rows, and no count. -/
  | full (kept : Usize) (rows1 : Slice server.Offer)
      (drop : server.table.drop_client_offers rows len offer.pool offer.key (num offer.address) =
        ok (kept, rows1))
      (hfull : rows1.val.length ≤ kept.val) :
      HoldRun rows len offer (none, rows1)

/-- The effect lemma of `table::hold`. -/
theorem hold_effect (rows : Slice server.Offer) (len : Usize) (offer : server.Offer)
    (r : Option Usize × Slice server.Offer) :
    server.table.hold rows len offer = ok r ↔ HoldRun rows len offer r := by
  unfold server.table.hold
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨⟨kept, rows1⟩, hd, h⟩ := bind_ok_iff.1 h
    by_cases hroom : kept < Slice.len rows1
    · have hroom' : kept.val < rows1.val.length := (len_lt rows1 kept).1 hroom
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rows1 kept offer hroom')
      obtain ⟨k2, hk2, hk2v⟩ := next kept (by have := rows1.property; omega)
      simp [hroom', hs, hk2] at h
      subst h
      exact .room kept rows1 hd hroom' k2 hk2v s (by rw [hsv, Slice.set_val_eq])
    · have hfull : rows1.val.length ≤ kept.val := by
        have := (len_lt rows1 kept).not.1 hroom
        omega
      have hroom'' : ¬ kept.val < rows1.val.length := by omega
      simp [hroom''] at h
      subst h
      exact .full kept rows1 hd hfull
  · intro hr
    cases hr with
    | room kept rows1 hd hroom' n hn rows2 hrows2 =>
      have hroom : kept < Slice.len rows1 := (len_lt rows1 kept).2 hroom'
      obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rows1 kept offer hroom')
      obtain ⟨k2, hk2, hk2v⟩ := next kept (by have := rows1.property; omega)
      have hk : k2 = n := UScalar.eq_of_val_eq (by omega)
      have hs' : s = rows2 := by
        apply (Slice.eq_iff _ _).2
        rw [hrows2, hsv, Slice.set_val_eq]
      subst hk hs'
      rw [hd, bind_ok]
      simp [hroom', hs, hk2]
    | full kept rows1 hd hfull =>
      have hroom' : ¬ kept.val < rows1.val.length := by omega
      rw [hd, bind_ok]
      simp [hroom']

end DhcpServerEffect
