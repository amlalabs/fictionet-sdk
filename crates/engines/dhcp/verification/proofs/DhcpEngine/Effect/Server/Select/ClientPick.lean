import DhcpEngine.Lemmas.Server.Select.Pick
import DhcpEngine.Effect.Server.Table.SpanIsKey

/-! # `select::client_pick`, the one place proofs read it

`client_pick config pool key code`: the first parameter of `code` for `key`
on `pool` (`span_is_key`).

Form: straight-line (one outcome). `client_pick_eq` is its equation lemma,
through `client_pick_loop_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerPicks DhcpServerView DhcpServerReplyCfg

set_option autoImplicit false

namespace DhcpServerSelect

theorem client_pick_loop_eq (vals : Slice U8) (s : Slice server.config.ClientParamRow)
    (pool : Usize)
    (k : server.Key) (code : U8) (hk : k.length.val ≤ 255)
    (hin : ∀ r ∈ s.val, SpanIn vals r.key.octets) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.client_pick_loop vals s pool k code i =
        ok (firstPick (s.val.drop i.val)
          (fun r => (r.pool == pool && r.code == code) && (keySpanOf vals.val r.key == keyOf k))
          (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    have hn' : ¬ i < Slice.len s := fun h => by have := (len_lt s i).1 h; omega
    rw [server.select.client_pick_loop]
    simp only [hn', ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.client_pick_loop]
    simp only [(len_lt s i).2 hi, ↓reduceIte, index_ok s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    obtain ⟨i2, hi2, hi2v⟩ := next i (by have := s.property; omega)
    have hrest : server.select.client_pick_loop vals s pool k code i2 =
        ok (firstPick (s.val.drop (i.val + 1))
          (fun r => (r.pool == pool && r.code == code) && (keySpanOf vals.val r.key == keyOf k))
          (·.value)) := by
      rw [ih i2 (by omega) (by omega), hi2v]
    by_cases hc : s.val[i.val].pool = pool ∧ s.val[i.val].code = code
    · simp only [hc, decide_true, Bool.and_self, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      rw [span_is_key_eq vals _ k (hin _ (List.getElem_mem hi)) hk, bind_ok]
      cases keySpanOf vals.val s.val[i.val].key == keyOf k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hi2, bind_ok, hrest]
      · simp
    · have hf : (decide (s.val[i.val].pool = pool) && decide (s.val[i.val].code = code)) = false :=
        by
        simpa using hc
      have hf' : (s.val[i.val].pool == pool && s.val[i.val].code == code) = false := by
        simpa using hc
      simp only [hf, hf', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hi2, bind_ok, hrest]

/-- The effect lemma of `select::client_pick`, on a key of at most 255
octets and client rows whose keys lie in `values`. -/
theorem client_pick_eq (c : server.config.Config) (pool : Usize) (k : server.Key) (code : U8)
    (hk : k.length.val ≤ 255) (hin : ∀ r ∈ c.clients.val, SpanIn c.values r.key.octets) :
    server.select.client_pick c pool k code =
      ok (firstPick c.clients.val
        (fun r => (r.pool == pool && r.code == code) && (keySpanOf c.values.val r.key == keyOf k))
        (·.value)) := by
  unfold server.select.client_pick
  rw [client_pick_loop_eq c.values c.clients pool k code hk hin _ 0#usize rfl (by simp)]
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero]

end DhcpServerSelect
