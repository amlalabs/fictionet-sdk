import DhcpEngine.Lemmas.Server.Lib
import DhcpEngine.Record.Build

/-! # `table::mark_declined`, the one place proofs read it

`mark_declined rows len address now_s`: the address's declined row
(`declined_row`) restamped with `now_s`; without one, a new row of the
address at `now_s` written after the rows in use when the arena has room
(the new count), or nothing and no count when it has none.

Form: branching. `MarkDeclinedRun` has one constructor per outcome and
`mark_declined_effect` is the iff. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- How `mark_declined` ends. -/
inductive MarkDeclinedRun (rows : Slice server.Declined) (len : Usize) (address : U32)
    (now : U64) : Option Usize × Slice server.Declined → Prop
  /-- The address's row restamped; the count unchanged. -/
  | restamp (i : Usize) (found : server.table.declined_row rows len address = ok (some i))
      (hi : i.val < rows.val.length) (rows' : Slice server.Declined)
      (hrows' : rows'.val = rows.val.set i.val { rows.val[i.val] with at_s := now }) :
      MarkDeclinedRun rows len address now (some len, rows')
  /-- No row of the address, and room: a new row written after the rows in use. -/
  | append (hnone : server.table.declined_row rows len address = ok none)
      (hroom : len.val < rows.val.length) (n : Usize) (hn : n.val = len.val + 1)
      (rows' : Slice server.Declined)
      (hrows' : rows'.val = rows.val.set len.val
        (DhcpBuild.declined (DhcpAddress.addr address) now)) :
      MarkDeclinedRun rows len address now (some n, rows')
  /-- No row of the address, and no room. -/
  | full (hnone : server.table.declined_row rows len address = ok none)
      (hfull : rows.val.length ≤ len.val) :
      MarkDeclinedRun rows len address now (none, rows)

/-- The effect lemma of `table::mark_declined`. -/
theorem mark_declined_effect (rows : Slice server.Declined) (len : Usize) (address : U32)
    (now : U64) (r : Option Usize × Slice server.Declined) :
    server.table.mark_declined rows len address now = ok r ↔
      MarkDeclinedRun rows len address now r := by
  unfold server.table.mark_declined
  simp only [DhcpAddress.from_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
    cases o with
    | none =>
      simp only at h
      by_cases hlt : len < Slice.len rows
      · have hl : len.val < rows.val.length := (len_lt rows len).1 hlt
        simp only [hlt, ↓reduceIte] at h
        obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Slice.update_spec rows len
          (DhcpBuild.declined (DhcpAddress.addr address) now) hl)
        obtain ⟨n, hn, hnv⟩ := next len (by have := rows.property; omega)
        simp only [DhcpBuild.declined] at hr1
        rw [hr1, bind_ok, hn, bind_ok] at h
        rw [← ok_inj h]
        exact .append ho hl n hnv r1 (by rw [hr1v, Slice.set_val_eq])
      · have hfull : rows.val.length ≤ len.val := by
          have := (len_lt rows len).not.1 hlt
          omega
        simp only [hlt, ↓reduceIte] at h
        rw [← ok_inj h]
        exact .full ho hfull
    | some i =>
      simp only at h
      by_cases hil : i.val < rows.val.length
      · obtain ⟨⟨d, back⟩, hm, hd, hback⟩ := ok_of_spec (Slice.index_mut_usize_spec rows i hil)
        rw [hm, bind_ok] at h
        rw [← ok_inj h]
        exact .restamp i ho hil _ (by rw [hback, hd, Slice.set_val_eq])
      · have hm : Slice.index_mut_usize rows i = fail .arrayOutOfBounds := by
          simp [Slice.index_mut_usize, Slice.index_usize, List.getElem?_eq_none
              (show rows.val.length ≤ i.val by
            omega)]
        rw [hm, bind_fail] at h
        simp at h
  · intro hr
    cases hr with
    | restamp i ho hil rows' hrows' =>
      obtain ⟨⟨d, back⟩, hm, hd, hback⟩ := ok_of_spec (Slice.index_mut_usize_spec rows i hil)
      rw [ho, bind_ok]
      simp only
      rw [hm, bind_ok, hback, hd]
      show ok (some len, rows.set i { rows.val[i.val] with at_s := now }) = ok (some len, rows')
      congr 2
      apply (Slice.eq_iff _ _).2
      rw [hrows', Slice.set_val_eq]
    | append ho hl n hnv rows' hrows' =>
      have hlt : len < Slice.len rows := (len_lt rows len).2 hl
      obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Slice.update_spec rows len
        (DhcpBuild.declined (DhcpAddress.addr address) now) hl)
      obtain ⟨n', hn', hnv'⟩ := next len (by have := rows.property; omega)
      have hnn : n' = n := UScalar.eq_of_val_eq (by omega)
      have hr : r1 = rows' := by
        apply (Slice.eq_iff _ _).2
        rw [hrows', hr1v, Slice.set_val_eq]
      subst hnn hr
      rw [ho, bind_ok]
      simp only [hlt, ↓reduceIte]
      simp only [DhcpBuild.declined] at hr1
      rw [hr1, bind_ok, hn', bind_ok]
    | full ho hfull =>
      have hlt : ¬ len < Slice.len rows := fun h => by
        have := (len_lt rows len).1 h
        omega
      rw [ho, bind_ok]
      simp only [hlt, ↓reduceIte]

end DhcpServerEffect
