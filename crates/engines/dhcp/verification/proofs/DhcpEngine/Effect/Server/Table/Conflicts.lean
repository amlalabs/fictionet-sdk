import DhcpEngine.Effect.Server.Table.EntryConflicts

/-! # `table::conflicts`, the one place proofs read it

`conflicts a b same_lease`: some entry of `a` conflicts with `b`
(`entry_conflicts`).

Form: straight-line (one outcome). `conflicts_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::conflicts`, on two sets of at most 154
entries inside their octets. -/
theorem conflicts_eq (a b : server.Params) (sameLease : Bool) (ha : a.count.val ≤ 154)
    (haw : ∀ x ∈ a.entries.val.take a.count.val, x.start.val + x.length.val ≤ 308)
    (hb : b.count.val ≤ 154)
    (hbw : ∀ x ∈ b.entries.val.take b.count.val, x.start.val + x.length.val ≤ 308) :
    server.table.conflicts a b sameLease =
      ok ((a.entries.val.take a.count.val).any (fun e => entryConflicts a e b sameLease)) := by
  have hl : (a.entries.val.take a.count.val).length = a.count.val := by
    rw [List.length_take, stored_entries_len]
    omega
  have h := any_loop (a.entries.val.take a.count.val) (by have := usize_ge_2_32; scalar_tac)
    (fun e => entryConflicts a e b sameLease) (server.table.conflicts_loop a b sameLease)
    (by
      intro i z hi hz
      have hic : i.val < a.count.val := by omega
      have hget : (a.entries.val.take a.count.val)[i.val] =
          a.entries.val[i.val]'(by rw [stored_entries_len]; omega) := by simp
      rw [server.table.conflicts_loop]
      simp only [(UScalar.lt_equiv i a.count).2 hic, ↓reduceIte, stored_index a i (by omega),
        bind_ok, hget]
      have hmem : a.entries.val[i.val]'(by rw [stored_entries_len]; omega) ∈
          a.entries.val.take a.count.val := by
        rw [← hget]
        exact List.getElem_mem _
      rw [entry_conflicts_eq a (a.entries.val[i.val]'(by rw [stored_entries_len]; omega)) b
        sameLease (haw _ hmem) hb hbw, bind_ok]
      cases entryConflicts a (a.entries.val[i.val]'(by rw [stored_entries_len]; omega)) b sameLease
      · simp only [Bool.false_eq_true, ↓reduceIte, hz, bind_ok]
      · simp)
    (by
      intro i hi
      have hn : ¬ i < a.count := fun h => by have := (UScalar.lt_equiv i a.count).1 h; omega
      rw [server.table.conflicts_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have hc : server.table.conflicts a b sameLease = server.table.conflicts_loop a b sameLease 0#usize
      := rfl
  rw [hc, h]
  rfl

end DhcpServerEffect
