import DhcpEngine.Lemmas.Server.Lib

/-! # `table::same_octets`, the one place proofs read it

`same_octets a b`: the two slices hold the same octets.

Form: straight-line (one outcome). `same_octets_eq` is its equation lemma,
through `same_octets_loop_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

private theorem same_octets_loop_eq (a b : Slice U8) (hlen : a.val.length = b.val.length) :
    ∀ (n : Nat) (i : Usize), a.val.length - i.val = n → i.val ≤ a.val.length →
      server.table.same_octets_loop a b i = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    rw [server.table.same_octets_loop]
    have hnlt : ¬ (i < Slice.len a) := fun h => by have := (len_lt a i).1 h; omega
    simp only [hnlt, ↓reduceIte]
    have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [h1, h2]
  | succ k ih =>
    intro i hn hi
    rw [server.table.same_octets_loop]
    have hia : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    have hmax : a.val.length ≤ Usize.max := by scalar_tac
    simp only [(len_lt a i).2 hia, ↓reduceIte, index_ok a i hia, index_ok b i hib, bind_ok]
    have hda : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hia
    have hdb : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hib
    rw [hda, hdb]
    split_ifs with hx
    · have hne : a.val[i.val] ≠ b.val[i.val] := bne_iff_ne.1 hx
      simp only [Result.ok.injEq]
      exact (decide_eq_false (fun h => hne (List.cons.inj h).1)).symm
    · have heq : a.val[i.val] = b.val[i.val] := by
        by_contra hc; exact hx (bne_iff_ne.2 hc)
      obtain ⟨i1, hi1, hi1v⟩ := next i (by omega)
      rw [hi1, bind_ok, ih i1 (by omega) (by omega), hi1v, heq]
      simp only [List.cons.injEq, true_and]

/-- The effect lemma of `table::same_octets`: list equality. -/
theorem same_octets_eq (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) := by
  unfold server.table.same_octets
  by_cases hl : a.val.length = b.val.length
  · have hne : ¬ (Slice.len a != Slice.len b) = true := by
      simp [Slice.len, hl]
    simp only [hne]
    rw [same_octets_loop_eq a b hl _ 0#usize rfl (by simp)]
    simp
  · have hne : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      exact hl (by simpa [Slice.len] using congrArg UScalar.val h)
    simp only [hne, ↓reduceIte]
    simp only [Result.ok.injEq]
    exact (decide_eq_false (fun h => hl (by rw [h]))).symm

end DhcpServerEffect
