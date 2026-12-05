import DhcpEngine.Lemmas.Server.Select.Pick

/-! # `select::subnet_pick`, the one place proofs read it

`subnet_pick config pool code`: the first parameter of `code` for `pool`'s
subnet.

Form: straight-line (one outcome). `subnet_pick_eq` is its equation lemma,
through `subnet_pick_loop_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerPicks

set_option autoImplicit false

namespace DhcpServerSelect

theorem subnet_pick_loop_eq (s : Slice server.config.SubnetParam) (pool : Usize) (code : U8) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.subnet_pick_loop s pool code i =
        ok (firstPick (s.val.drop i.val) (fun r => r.pool == pool && r.code == code) (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    have hn' : ¬ i < Slice.len s := fun h => by have := (len_lt s i).1 h; omega
    rw [server.select.subnet_pick_loop]
    simp only [hn', ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.subnet_pick_loop]
    simp only [(len_lt s i).2 hi, ↓reduceIte, index_ok s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    by_cases hc : (s.val[i.val].pool == pool && s.val[i.val].code == code) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc]
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
      simp only [hc, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := next i (by have := s.property; omega)
      rw [hi2, bind_ok, ih i2 (by omega) (by omega), hi2v]

/-- The effect lemma of `select::subnet_pick`. -/
theorem subnet_pick_eq (c : server.config.Config) (pool : Usize) (code : U8) :
    server.select.subnet_pick c pool code =
      ok (firstPick c.subnets.val (fun r => r.pool == pool && r.code == code) (·.value)) := by
  unfold server.select.subnet_pick
  rw [subnet_pick_loop_eq c.subnets pool code _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerSelect
