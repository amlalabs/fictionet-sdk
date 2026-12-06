import FictionetEngineDhcp.Groups.same_loop
import FictionetEngineDhcp.Groups.U8_Insts_Fictionet_engine_dhcpSame_same
import DhcpEngine.Effect.Result

/-! # `same` on octets, the one place proofs read it

Form: one outcome, `same_u8_eq`: two octet slices are the same exactly when
their lists are equal (the loop, `same_u8_loop_eq`, compares the rest from
an index). These are the only proofs that unfold `same` and `same_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

theorem same_u8_loop_eq (a b : Slice U8) (heq : a.val.length = b.val.length)
    (equal : Bool) (i : Usize) (hi : i.val ≤ a.val.length) :
    same_loop U8.Insts.Fictionet_engine_dhcpSame a b equal i =
      ok (equal && decide (a.val.drop i.val = b.val.drop i.val)) := by
  have hdec : ∀ k (equal : Bool) (i : Usize),
      a.val.length - i.val = k → i.val ≤ a.val.length →
      same_loop U8.Insts.Fictionet_engine_dhcpSame a b equal i =
        ok (equal && decide (a.val.drop i.val = b.val.drop i.val)) := by
    intro k
    induction k with
    | zero =>
      intro equal i hk hi
      rw [same_loop]
      have hlena : (Slice.len a).val = a.val.length := by simp [Slice.len]
      have hnlt : ¬ (i < Slice.len a) := fun h => by
        have := (UScalar.lt_equiv _ _).1 h; omega
      simp only [hnlt, ↓reduceIte]
      have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      simp [h1, h2]
    | succ k ih =>
      intro equal i hk hi
      rw [same_loop]
      have hlena : (Slice.len a).val = a.val.length := by simp [Slice.len]
      have hlt : i < Slice.len a := (UScalar.lt_equiv _ _).2 (by omega)
      simp only [hlt, ↓reduceIte]
      have hia : i.val < a.val.length := by omega
      have hib : i.val < b.val.length := by omega
      have hxa : Slice.index_usize a i = ok a.val[i.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hia]
      have hxb : Slice.index_usize b i = ok b.val[i.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hib]
      have hsame : U8.Insts.Fictionet_engine_dhcpSame.same a.val[i.val] b.val[i.val] =
          ok (decide (a.val[i.val] = b.val[i.val])) := rfl
      obtain ⟨i2, hi2, hi2v⟩ := DhcpEffect.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp only [hxa, hxb, hsame, hi2, bind_ok]
      have h1 : (1#usize).val = 1 := rfl
      rw [ih (equal && decide (a.val[i.val] = b.val[i.val])) i2 (by omega) (by omega)]
      rw [hi2v, h1]
      have hda : a.val.drop i.val = a.val[i.val] :: a.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hia
      have hdb : b.val.drop i.val = b.val[i.val] :: b.val.drop (i.val + 1) :=
        List.drop_eq_getElem_cons hib
      rw [hda, hdb]
      cases equal <;> by_cases hx : a.val[i.val] = b.val[i.val] <;>
        by_cases hr : a.val.drop (i.val + 1) = b.val.drop (i.val + 1) <;>
        simp only [hx, hr, List.cons.injEq, and_true, and_false,
          decide_true, decide_false, Bool.and_true, Bool.and_false]
  exact hdec (a.val.length - i.val) equal i rfl hi

theorem same_u8_eq (a b : Slice U8) :
    same U8.Insts.Fictionet_engine_dhcpSame a b = ok (decide (a.val = b.val)) := by
  unfold same
  by_cases hlen : Slice.len a = Slice.len b
  · have hl : a.val.length = b.val.length := by
      have := congrArg UScalar.val hlen
      simpa [Slice.len] using this
    simp only [bne_iff_ne, ne_eq, hlen, not_true_eq_false, ↓reduceIte]
    rw [same_u8_loop_eq a b hl true 0#usize (by scalar_tac)]
    simp
  · have hl : a.val.length ≠ b.val.length := fun he => hlen (UScalar.eq_of_val_eq (by
      simpa [Slice.len] using he))
    have hne : a.val ≠ b.val := fun h => hl (congrArg List.length h)
    simp [hlen, hne]

end DhcpEngineClient
