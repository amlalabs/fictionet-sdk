import FictionetEngineDns
import Queue
import DnsEngine.Effect.Lib.Bind

/-! # `table::drop_where`, the one place proofs read it

`table::drop_where` takes each queued item out once and puts back the ones
the test does not pick, in order. On a queue holding `xs`, for a test that
answers `p` on every item of `xs`, the queue after the call holds
`xs.filter (!p ·)`. `drop_where_spec` is the only proof that reads the loop
`table.drop_where_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Table

variable {T K : Type} {N : Usize}

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_pred (a : Usize) (h : 0 < a.val) :
    ∃ c : Usize, a - 1#usize = ok c ∧ c.val = a.val - 1 := by
  obtain ⟨c, hc, hv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨c, hc, by simp at hv; omega⟩

/-- The loop after `k` more rounds: the first `k` items read, and the ones
the test does not pick moved to the back. -/
private theorem drop_where_loop_spec (inst : table.Test K T) (test : K) (p : T → Bool) :
    ∀ (k : Nat) (left : Usize) (q : fictionet_core.queue.Queue T N) (zs : List T),
      left.val = k → k ≤ zs.length →
      (∀ x ∈ zs.take k, inst.test test x = ok (p x)) → QueueProofs.Holds q zs →
      ∃ q', table.drop_where_loop inst q test left = ok q' ∧
        QueueProofs.Holds q' (zs.drop k ++ (zs.take k).filter (fun x => !p x)) := by
  intro k
  induction k with
  | zero =>
    intro left q zs hl _ _ hh
    have hng : ¬ (left > 0#usize) := by scalar_tac
    refine ⟨q, ?_, by simpa using hh⟩
    unfold table.drop_where_loop; simp [hng]
  | succ k ih =>
    intro left q zs hl hle htest hh
    cases zs with
    | nil => simp at hle
    | cons x rest =>
      have hpos : left > 0#usize := by scalar_tac
      have hlenR : k ≤ rest.length := by simp at hle; omega
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      obtain ⟨left1, hleft1, hleft1v⟩ := usize_pred left (by scalar_tac)
      have hx : inst.test test x = ok (p x) := htest x (by simp)
      have htest' : ∀ y ∈ rest.take k, inst.test test y = ok (p y) :=
        fun y hy => htest y (by simp [List.take_succ_cons, hy])
      cases hp : p x with
      | true =>
        obtain ⟨q', hloop, hh'⟩ := ih left1 q1 rest (by omega) hlenR htest' hh1
        refine ⟨q', ?_, ?_⟩
        · unfold table.drop_where_loop
          simp [hpos, hpop, hx, hp, hleft1, hloop]
        · simpa [List.drop_succ_cons, List.take_succ_cons, hp] using hh'
      | false =>
        obtain ⟨r, q2, hpush, hcase⟩ := QueueProofs.push_spec q1 rest hh1 x
        have hh2 : QueueProofs.Holds q2 (rest ++ [x]) := by
          rcases hcase with ⟨_, _, h⟩ | ⟨hfull, _, _⟩
          · exact h
          · have hcap := hh.2.1; simp at hcap hfull; omega
        have htake : (rest ++ [x]).take k = rest.take k := List.take_append_of_le_length hlenR
        have hdrop : (rest ++ [x]).drop k = rest.drop k ++ [x] :=
          List.drop_append_of_le_length hlenR
        obtain ⟨q', hloop, hh'⟩ := ih left1 q2 (rest ++ [x]) (by omega) (by simp; omega)
          (by rw [htake]; exact htest') hh2
        refine ⟨q', ?_, ?_⟩
        · unfold table.drop_where_loop
          simp [hpos, hpop, hx, hp, hpush, hleft1, hloop]
        · rw [hdrop, htake, List.append_assoc] at hh'
          simpa [List.drop_succ_cons, List.take_succ_cons, hp] using hh'

/-- The effect of `table::drop_where`: the queue holds the items the test
does not pick, in order. -/
theorem drop_where_spec (inst : table.Test K T) (q : fictionet_core.queue.Queue T N) (test : K)
    (xs : List T) (p : T → Bool) (htest : ∀ x ∈ xs, inst.test test x = ok (p x))
    (hh : QueueProofs.Holds q xs) :
    ∃ q', table.drop_where inst q test = ok q' ∧
      QueueProofs.Holds q' (xs.filter (fun x => !p x)) := by
  unfold table.drop_where fictionet_core.queue.Queue.impl.len
  obtain ⟨q', hloop, hh'⟩ := drop_where_loop_spec inst test p xs.length q.len q xs
    hh.1 (le_refl _) (by rw [List.take_length]; exact htest) hh
  refine ⟨q', ?_, by simpa using hh'⟩
  simp only [bind_ok]; exact hloop

/-! ## res-rest -/

/-- A run of the loop with `k` rounds left tested each of the first `k`
items, and every test answered. -/
private theorem drop_where_loop_tests (inst : table.Test K T) (test : K) :
    ∀ (k : Nat) (left : Usize) (q : fictionet_core.queue.Queue T N) (zs : List T) (r : fictionet_core.queue.Queue T N),
      left.val = k → k ≤ zs.length → QueueProofs.Holds q zs →
      table.drop_where_loop inst q test left = ok r →
      ∀ x ∈ zs.take k, ∃ b, inst.test test x = ok b := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ x hx; simp at hx
  | succ k ih =>
    intro left q zs r hl hle hh h
    cases zs with
    | nil => simp at hle
    | cons x rest =>
      have hpos : left > 0#usize := by scalar_tac
      have hlenR : k ≤ rest.length := by simp at hle; omega
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      obtain ⟨left1, hleft1, hleft1v⟩ := usize_pred left (by scalar_tac)
      rw [table.drop_where_loop] at h
      simp only [hpos, ↓reduceIte] at h
      obtain ⟨⟨o, q1'⟩, hpop', h⟩ := DnsEffect.Lib.bind_ok_inv h
      rw [hpop] at hpop'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hpop')
      obtain ⟨q2, hm, h⟩ := DnsEffect.Lib.bind_ok_inv h
      obtain ⟨left1', hl1, h⟩ := DnsEffect.Lib.bind_ok_inv h
      rw [hleft1] at hl1
      obtain rfl := DnsEffect.Lib.ok_inj hl1
      simp only [List.head?_cons] at hm
      obtain ⟨b, hx, hm⟩ := DnsEffect.Lib.bind_ok_inv hm
      have hrest : ∀ zs', k ≤ zs'.length → QueueProofs.Holds q2 zs' → zs'.take k = rest.take k →
          ∀ y ∈ (x :: rest).take (k + 1), ∃ b, inst.test test y = ok b := by
        intro zs' hle' hh' htk y hy
        have ih' := ih left1 q2 zs' r (by omega) hle' hh' h
        rw [htk] at ih'
        simp only [List.take_succ_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨b, hx⟩
        · exact ih' y hy
      cases b with
      | true =>
        simp only [↓reduceIte] at hm
        obtain rfl := DnsEffect.Lib.ok_inj hm
        exact hrest rest hlenR hh1 rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨⟨u, q3⟩, hpush', hm⟩ := DnsEffect.Lib.bind_ok_inv hm
        obtain rfl := DnsEffect.Lib.ok_inj hm
        obtain ⟨r', q2', hpush, hcase⟩ := QueueProofs.push_spec q1 rest hh1 x
        rw [hpush] at hpush'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hpush')
        rcases hcase with ⟨_, _, hh2⟩ | ⟨hfull, _, _⟩
        · exact hrest (rest ++ [x]) (by simp; omega) hh2 (List.take_append_of_le_length hlenR)
        · have hcap := hh.2.1; simp at hcap hfull; omega

/-- A run of `table::drop_where` on a queue holding `xs` tested every item of
`xs`, and every test answered. -/
theorem drop_where_tests (inst : table.Test K T) (q : fictionet_core.queue.Queue T N) (test : K)
    (xs : List T) (hh : QueueProofs.Holds q xs) {r : fictionet_core.queue.Queue T N}
    (h : table.drop_where inst q test = ok r) : ∀ x ∈ xs, ∃ b, inst.test test x = ok b := by
  unfold table.drop_where fictionet_core.queue.Queue.impl.len at h
  simp only [bind_ok] at h
  have := drop_where_loop_tests inst test xs.length q.len q xs r hh.1 (le_refl _) hh h
  rwa [List.take_length] at this

end DnsEffect.Table
