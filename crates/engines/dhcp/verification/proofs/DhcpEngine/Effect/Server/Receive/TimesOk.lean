import DhcpEngine.Effect.Server.Receive.Before
import DhcpEngine.Effect.Server.Receive.Eighths

/-! # `receive::times_ok`, the one place proofs read it

`times_ok lease t1 t2`: a reply carrying lease time `lease` and timers `t1`
and `t2` meets RFC 2131's order of the times, counted in eighths of a
second (`eighths`): T1 before T2 before the lease end, an absent T1 being
half the lease and an absent T2 seven eighths of it; or, for an infinite
lease, no finite timer at all.

Form: straight-line. `times_ok_eq` is its equation lemma, with the answer
`timesB`. It is the only proof that unfolds `receive::times_ok`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerRecv

/-- `times_ok` of lease `lease` and timers `t1`, `t2`, in eighths. -/
def timesB (lease : Duration) (t1 t2 : Option Duration) : Bool :=
  let l := eighthsOf lease
  let e1 := match t1 with
    | some d => eighthsOf d
    | none => l.map (· / 2)
  let e2 := match t2 with
    | some d => eighthsOf d
    | none => l.map (fun x => x / 8 * 7)
  (beforeN e1 e2 && beforeN e2 l) || (l.isNone && e1.isNone && e2.isNone)

private theorem eighths_seconds (n : U32) :
    ∃ e, server.receive.eighths (.Seconds n) = ok (some e) ∧ e.val = 8 * n.val :=
  ⟨eighthsWord n, by rw [eighths_eq]; rfl, eighthsWord_val n⟩

private theorem timer_eighths (d : Duration) :
    ∃ e : Option U64, server.receive.eighths d = ok e ∧ e.map UScalar.val = eighthsOf d :=
  ⟨inEighths d, eighths_eq d, inEighths_map d⟩

private theorem half_spec (x : U64) : ∃ q, x / 2#u64 = ok q ∧ q.val = x.val / 2 :=
  DhcpServerEffect.ok_of_spec (U64.div_spec x (y := 2#u64) (by simp))

private theorem seven_spec (x : U64) (hx : x.val ≤ 8 * 4294967295) :
    ∃ i q, x / 8#u64 = ok i ∧ i * 7#u64 = ok q ∧ q.val = x.val / 8 * 7 := by
  obtain ⟨i, hi, hiv⟩ := DhcpServerEffect.ok_of_spec (U64.div_spec x (y := 8#u64) (by simp))
  obtain ⟨q, hq, hqv⟩ := DhcpServerEffect.ok_of_spec
    (U64.mul_spec (x := i) (y := 7#u64) (by scalar_tac))
  refine ⟨i, q, hi, ⟨hq, ?_⟩⟩
  rw [hqv, hiv]
  rfl

private theorem ite_ok (p : Prop) [Decidable p] :
    (if p then ok true else ok false : Result Bool) = ok (decide p) := by
  by_cases h : p <;> simp [h]

/-- The effect lemma of `receive::times_ok`. -/
theorem times_ok_eq (lease : Duration) (t1 t2 : Option Duration) :
    server.receive.times_ok lease t1 t2 = ok (timesB lease t1 t2) := by
  unfold server.receive.times_ok
  cases lease with
  | Infinity =>
    rw [eighths_eq .Infinity, inEighths_infinity, bind_ok]
    rcases t1 with _ | d1 <;> rcases t2 with _ | d2
    · rw [bind_pair _ none none _ (by simp only [bind_ok])]
      rw [bind_pair _ none none _ (by simp only [bind_ok])]
      simp only [before_eq, bind_ok]
      simp [timesB, eighthsOf, beforeN]
    · obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ none none _ (by simp only [bind_ok])]
      rw [bind_pair _ none e2 _ (by simp only [he2, bind_ok])]
      simp only [before_eq, bind_ok]
      simp only [timesB]
      rw [← he2v]
      rcases e2 with _ | x2 <;> simp [eighthsOf, beforeN]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      rw [bind_pair _ none e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ none none _ (by simp only [bind_ok])]
      simp only [before_eq, bind_ok]
      simp only [timesB]
      rw [← he1v]
      rcases e1 with _ | x1 <;> simp [eighthsOf, beforeN]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ none e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ none e2 _ (by simp only [he2, bind_ok])]
      simp only [before_eq, bind_ok]
      simp only [timesB]
      rw [← he1v, ← he2v]
      rcases e1 with _ | x1 <;> rcases e2 with _ | x2 <;> simp [ite_ok, eighthsOf, beforeN]
  | Seconds n =>
    obtain ⟨l, hl, hlv⟩ := eighths_seconds n
    have hn : n.val < 2 ^ 32 := by have := n.hmax; simpa [UScalarTy.numBits] using this
    have hlb : l.val ≤ 8 * 4294967295 := by omega
    rw [hl, bind_ok]
    obtain ⟨q, hq, hqv⟩ := half_spec l
    obtain ⟨i, s, hi, ⟨hs, hsv⟩⟩ := seven_spec l hlb
    rcases t1 with _ | d1 <;> rcases t2 with _ | d2
    · rw [bind_pair _ (some l) (some q) _ (by simp only [hq, bind_ok])]
      rw [bind_pair _ (some l) (some s) _ (by simp only [hi, hs, bind_ok])]
      simp only [before_eq, bind_ok]
      simp only [timesB]
      simp [ite_ok, eighthsOf, beforeN, Option.map_some, hqv, hsv, hlv]
    · obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ (some l) (some q) _ (by simp only [hq, bind_ok])]
      rw [bind_pair _ (some l) e2 _ (by simp only [he2, bind_ok])]
      simp only [before_eq, bind_ok]
      simp only [timesB]
      rw [← he2v]
      rcases e2 with _ | x2 <;> simp [ite_ok, eighthsOf, beforeN, Option.map_some, hqv, hlv]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      rw [bind_pair _ (some l) e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ (some l) (some s) _ (by simp only [hi, hs, bind_ok])]
      simp only [before_eq, bind_ok]
      simp only [timesB]
      rw [← he1v]
      rcases e1 with _ | x1 <;> simp [ite_ok, eighthsOf, beforeN, Option.map_some, hsv, hlv]
    · obtain ⟨e1, he1, he1v⟩ := timer_eighths d1
      obtain ⟨e2, he2, he2v⟩ := timer_eighths d2
      rw [bind_pair _ (some l) e1 _ (by simp only [he1, bind_ok])]
      rw [bind_pair _ (some l) e2 _ (by simp only [he2, bind_ok])]
      simp only [before_eq, bind_ok]
      simp only [timesB]
      rw [← he1v, ← he2v]
      rcases e1 with _ | x1 <;> rcases e2 with _ | x2 <;>
        simp [ite_ok, eighthsOf, beforeN, Option.map_some, hlv]

end DhcpServerRecv
