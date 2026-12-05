import FictionetEngineDns
import Queue
import DnsEngine.Effect.Lib.Bind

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

/-! ## res-rest -/

/-- A run of the loop with `k` rounds left tested each of the first `k`
items, and every test answered. -/
private theorem queue_any_loop_tests (inst : table.Test K T) (test : K) :
    ∀ (k : Nat) (left : Usize) (q : fictionet_core.queue.Queue T N) (zs : List T) (found : Bool) (r : (Bool × fictionet_core.queue.Queue T N)),
      left.val = k → k ≤ zs.length → QueueProofs.Holds q zs →
      table.queue_any_loop inst q test found left = ok r →
      ∀ x ∈ zs.take k, ∃ b, inst.test test x = ok b := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ x hx; simp at hx
  | succ k ih =>
    intro left q zs found r hl hle hh h
    cases zs with
    | nil => simp at hle
    | cons x rest =>
      have hpos : left > 0#usize := by scalar_tac
      have hlenR : k ≤ rest.length := by simp at hle; omega
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      obtain ⟨left1, hleft1, hleft1v⟩ := usize_pred left (by scalar_tac)
      rw [table.queue_any_loop] at h
      simp only [hpos, ↓reduceIte] at h
      obtain ⟨⟨o, q1'⟩, hpop', h⟩ := DnsEffect.Lib.bind_ok_inv h
      rw [hpop] at hpop'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hpop')
      obtain ⟨⟨q2, found1⟩, hm, h⟩ := DnsEffect.Lib.bind_ok_inv h
      obtain ⟨left1', hl1, h⟩ := DnsEffect.Lib.bind_ok_inv h
      rw [hleft1] at hl1
      obtain rfl := DnsEffect.Lib.ok_inj hl1
      simp only [List.head?_cons] at hm
      obtain ⟨b, hx, hm⟩ := DnsEffect.Lib.bind_ok_inv hm
      obtain ⟨⟨u, q3⟩, hpush', hm⟩ := DnsEffect.Lib.bind_ok_inv hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hm)
      obtain ⟨r', q2', hpush, hcase⟩ := QueueProofs.push_spec q1 rest hh1 x
      rw [hpush] at hpush'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hpush')
      have hh2 : QueueProofs.Holds q2' (rest ++ [x]) := by
        rcases hcase with ⟨_, _, h⟩ | ⟨hfull, _, _⟩
        · exact h
        · have hcap := hh.2.1; simp at hcap hfull; omega
      have htake : (rest ++ [x]).take k = rest.take k := List.take_append_of_le_length hlenR
      have ih' := ih left1 q2' (rest ++ [x]) _ r (by omega) (by simp; omega) hh2 h
      rw [htake] at ih'
      intro y hy
      simp only [List.take_succ_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨b, hx⟩
      · exact ih' y hy

/-- A run of `table::queue_any` on a queue holding `xs` tested every item of
`xs`, and every test answered. -/
theorem queue_any_tests (inst : table.Test K T) (q : fictionet_core.queue.Queue T N) (test : K)
    (xs : List T) (hh : QueueProofs.Holds q xs) {r : (Bool × fictionet_core.queue.Queue T N)}
    (h : table.queue_any inst q test = ok r) : ∀ x ∈ xs, ∃ b, inst.test test x = ok b := by
  unfold table.queue_any fictionet_core.queue.Queue.impl.len at h
  simp only [bind_ok] at h
  have := queue_any_loop_tests inst test xs.length q.len q xs false r hh.1 (le_refl _) hh h
  rwa [List.take_length] at this

/-- The test as a function: its answer on each item it answers. -/
noncomputable def answer (inst : table.Test K T) (test : K) (x : T) : Bool :=
  Classical.epsilon (fun b => inst.test test x = ok b)

theorem answer_eq {inst : table.Test K T} {test : K} {x : T}
    (hx : ∃ b, inst.test test x = ok b) : inst.test test x = ok (answer inst test x) :=
  Classical.epsilon_spec hx

end DnsEffect.Table
