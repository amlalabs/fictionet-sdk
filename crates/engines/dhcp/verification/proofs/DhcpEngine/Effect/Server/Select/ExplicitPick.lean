import DhcpEngine.Lemmas.Server.Select.Pick

/-! # `select::explicit_pick`, the one place proofs read it

`explicit_pick config code`: the first explicit default of `code`.

Form: straight-line (one outcome). `explicit_pick_eq` is its equation lemma,
through `explicit_pick_loop_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerPicks

set_option autoImplicit false

namespace DhcpServerSelect

theorem explicit_pick_loop_eq (s : Slice server.config.ParamRow) (code : U8) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.explicit_pick_loop s code i =
        ok (firstPick (s.val.drop i.val) (fun r => r.code == code) (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    have hn' : ¬ i < Slice.len s := fun h => by have := (len_lt s i).1 h; omega
    rw [server.select.explicit_pick_loop]
    simp only [hn', ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.explicit_pick_loop]
    simp only [(len_lt s i).2 hi, ↓reduceIte, index_ok s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    by_cases hc : s.val[i.val].code = code
    · simp [hc]
    · simp only [hc, ↓reduceIte, beq_iff_eq]
      obtain ⟨i2, hi2, hi2v⟩ := next i (by have := s.property; omega)
      rw [hi2, bind_ok, ih i2 (by omega) (by omega), hi2v]

/-- The effect lemma of `select::explicit_pick`. -/
theorem explicit_pick_eq (c : server.config.Config) (code : U8) :
    server.select.explicit_pick c code =
      ok (firstPick c.explicit.val (fun r => r.code == code) (·.value)) := by
  unfold server.select.explicit_pick
  rw [explicit_pick_loop_eq c.explicit code _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerSelect
