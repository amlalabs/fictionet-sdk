import FictionetEngineDns
import Queue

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

end DnsEffect.Table
