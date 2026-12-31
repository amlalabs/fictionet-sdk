import DhcpEngine.Record.Address
import DhcpEngine.Effect.Server.Config.Leasing
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::outside_rows`, the one place proofs read it

`outside_rows rows len pools`: how many of the first `len` declined rows
hold an address no pool leases (`leased`).

Form: straight-line (one outcome). `outside_rows_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::outside_rows`. -/
theorem outside_rows_eq (rows : Slice server.Declined) (len : Usize)
    (pools : Slice server.config.PoolRow) (hlen : len.val ≤ rows.val.length) :
    ∃ r : Usize, server.table.outside_rows rows len pools = ok r ∧
      r.val = (rows.val.take len.val).countP (fun d => !leasedIn pools.val (num d.address)) := by
  have key : ∀ k (count i : Usize), len.val - i.val = k → i.val ≤ len.val → count.val ≤ i.val →
      ∃ r : Usize, server.table.outside_rows_loop rows len pools count i = ok r ∧
        r.val = count.val + ((rows.val.take len.val).drop i.val).countP
          (fun d => !leasedIn pools.val (num d.address)) := by
    intro k
    induction k with
    | zero =>
      intro count i hk hi hc
      rw [server.table.outside_rows_loop]
      have hnot : ¬ (i < len) := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      simp only [hnot, ↓reduceIte]
      refine ⟨count, rfl, ?_⟩
      rw [List.drop_eq_nil_of_le (by simp; omega)]
      simp
    | succ k ih =>
      intro count i hk hi hc
      have hlt : i.val < len.val := by omega
      rw [server.table.outside_rows_loop]
      simp only [(UScalar.lt_equiv i len).2 hlt, ↓reduceIte]
      rw [index_ok rows i (by omega), bind_ok, DhcpAddress.to_bits_eq, bind_ok, leased_eq, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := next i (by have := rows.property; omega)
      have hdrop : (rows.val.take len.val).drop i.val =
          rows.val[i.val] :: (rows.val.take len.val).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp
      rw [hdrop, List.countP_cons]
      cases ho : leasedIn pools.val (num rows.val[i.val].address)
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨c2, hc2, hc2v⟩ := ok_of_spec
          (Usize.add_spec (x := count) (y := 1#usize) (by have := rows.property; scalar_tac))
        have hc2v' : c2.val = count.val + 1 := by simpa using hc2v
        rw [hc2, bind_ok, hi2, bind_ok]
        obtain ⟨r, hr, hrv⟩ := ih c2 i2 (by omega) (by omega) (by omega)
        refine ⟨r, hr, ?_⟩
        rw [hrv, hi2v, hc2v']
        omega
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_ok]
        rw [hi2, bind_ok]
        obtain ⟨r, hr, hrv⟩ := ih count i2 (by omega) (by omega) (by omega)
        refine ⟨r, hr, ?_⟩
        rw [hrv, hi2v]
        omega
  obtain ⟨r, hr, hrv⟩ := key _ 0#usize 0#usize rfl (Nat.zero_le _) (Nat.le_refl _)
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  simp

end DhcpServerEffect
