import FictionetEngineDns
import Queue

/-! # `table::queue_any`, the one place proofs read it

`table::queue_any` takes each queued item out and puts it back, once round,
and answers whether the test picked one. On a queue holding `xs`, for a test
that answers `p` on every item of `xs`, the call answers `xs.any p` and a
queue that holds `xs` again. `queue_any_spec` is the only proof that reads
the loop `table.queue_any_loop`. -/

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

/-- The loop after `k` more rounds: the first `k` items read, in order, and
moved to the back. -/
private theorem queue_any_loop_spec (inst : table.Test K T) (test : K) (p : T → Bool) :
    ∀ (k : Nat) (left : Usize) (q : fictionet_core.queue.Queue T N) (zs : List T)
      (found : Bool), left.val = k → k ≤ zs.length →
      (∀ x ∈ zs.take k, inst.test test x = ok (p x)) → QueueProofs.Holds q zs →
      ∃ q', table.queue_any_loop inst q test found left = ok (found || (zs.take k).any p, q') ∧
        QueueProofs.Holds q' (zs.drop k ++ zs.take k) := by
  intro k
  induction k with
  | zero =>
    intro left q zs found hl _ _ hh
    have hng : ¬ (left > 0#usize) := by scalar_tac
    refine ⟨q, ?_, by simpa using hh⟩
    unfold table.queue_any_loop; simp [hng]
  | succ k ih =>
    intro left q zs found hl hle htest hh
    cases zs with
    | nil => simp at hle
    | cons x rest =>
      have hpos : left > 0#usize := by scalar_tac
      have hlenR : k ≤ rest.length := by simp at hle; omega
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      obtain ⟨r, q2, hpush, hcase⟩ := QueueProofs.push_spec q1 rest hh1 x
      have hh2 : QueueProofs.Holds q2 (rest ++ [x]) := by
        rcases hcase with ⟨_, _, h⟩ | ⟨hfull, _, _⟩
        · exact h
        · have hcap := hh.2.1; simp at hcap hfull; omega
      obtain ⟨left1, hleft1, hleft1v⟩ := usize_pred left (by scalar_tac)
      have htake : (rest ++ [x]).take k = rest.take k := List.take_append_of_le_length hlenR
      have hdrop : (rest ++ [x]).drop k = rest.drop k ++ [x] := List.drop_append_of_le_length hlenR
      have hx : inst.test test x = ok (p x) := htest x (by simp)
      obtain ⟨q', hloop, hh'⟩ := ih left1 q2 (rest ++ [x]) (found || p x)
        (by omega) (by simp; omega)
        (fun y hy => htest y (by rw [htake] at hy; simp [List.take_succ_cons, hy]))
        hh2
      refine ⟨q', ?_, ?_⟩
      · unfold table.queue_any_loop
        simp [hpos, hpop, hx, hpush, hleft1, hloop, htake, List.take_succ_cons, Bool.or_assoc]
      · rw [hdrop, htake, List.append_assoc, List.singleton_append] at hh'
        simpa [List.drop_succ_cons, List.take_succ_cons] using hh'

/-- The effect of `table::queue_any`: whether an item of the queue passes the
test, and the queue holding the same items. -/
theorem queue_any_spec (inst : table.Test K T) (q : fictionet_core.queue.Queue T N) (test : K)
    (xs : List T) (p : T → Bool) (htest : ∀ x ∈ xs, inst.test test x = ok (p x))
    (hh : QueueProofs.Holds q xs) :
    ∃ q', table.queue_any inst q test = ok (xs.any p, q') ∧ QueueProofs.Holds q' xs := by
  unfold table.queue_any fictionet_core.queue.Queue.impl.len
  obtain ⟨q', hloop, hh'⟩ := queue_any_loop_spec inst test p xs.length q.len q xs false
    hh.1 (le_refl _) (by rw [List.take_length]; exact htest) hh
  refine ⟨q', ?_, by simpa using hh'⟩
  simp only [bind_ok]; rw [hloop]; simp

end DnsEffect.Table
