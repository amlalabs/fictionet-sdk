import FictionetEngineDns
import Queue
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Queue.Len
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Queue.Push
import DnsEngine.Effect.Queue.Pop

/-! # `table::drop_where`, the one place proofs read it

`table::drop_where` takes each queued item out once and puts back the ones
the test does not pick, in order. `drop_where_effect` states a run as a
`DropWalk`, round by round. The facts after it read the walk on a queue holding
`xs`: every item of `xs` was tested (`DropWalk.tests`), and for a test that
answers `p` on them the queue after the call holds `xs.filter (!p ·)`
(`DropWalk.holds`); such a test always gives a run (`DropWalk.total`). This
file is the only one that unfolds `table.drop_where`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Queue DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Table

variable {T K : Type} {N : Usize}

/-- The rounds of `table::drop_where_loop` with `left` rounds to go, from
queue `q` to the queue `r` it answers. -/
inductive DropWalk (inst : table.Test K T) (test : K) :
    fictionet_core.queue.Queue T N → Usize → fictionet_core.queue.Queue T N → Prop
  /-- No round left: the queue as it is. -/
  | done {q : fictionet_core.queue.Queue T N} {left : Usize} (stop : ¬ left > 0#usize) :
      DropWalk inst test q left q
  /-- The queue had no item to take. -/
  | empty {q q1 r : fictionet_core.queue.Queue T N} {left left1 : Usize} (more : left > 0#usize)
      (pop : fictionet_core.queue.Queue.pop q = ok (none, q1)) (next : left - 1#usize = ok left1)
      (rest : DropWalk inst test q1 left1 r) : DropWalk inst test q left r
  /-- The test picked the item: it stays out. -/
  | drop {q q1 r : fictionet_core.queue.Queue T N} {x : T} {left left1 : Usize}
      (more : left > 0#usize) (pop : fictionet_core.queue.Queue.pop q = ok (some x, q1))
      (picked : inst.test test x = ok true) (next : left - 1#usize = ok left1)
      (rest : DropWalk inst test q1 left1 r) : DropWalk inst test q left r
  /-- The test passed the item over: it goes to the back. -/
  | keep {q q1 q2 r : fictionet_core.queue.Queue T N} {x : T} {u : core.result.Result Unit T}
      {left left1 : Usize} (more : left > 0#usize)
      (pop : fictionet_core.queue.Queue.pop q = ok (some x, q1))
      (passed : inst.test test x = ok false)
      (push : fictionet_core.queue.Queue.push q1 x = ok (u, q2))
      (next : left - 1#usize = ok left1)
      (rest : DropWalk inst test q2 left1 r) : DropWalk inst test q left r

private theorem loop_walk (inst : table.Test K T) (test : K) :
    ∀ (n : Nat) (q : fictionet_core.queue.Queue T N) (left : Usize)
      (r : fictionet_core.queue.Queue T N), left.val = n →
      table.drop_where_loop inst q test left = ok r → DropWalk inst test q left r := by
  intro n
  induction n with
  | zero =>
    intro q left r hl h
    have hng : ¬ left > 0#usize := by scalar_tac
    rw [table.drop_where_loop] at h
    simp only [hng, ↓reduceIte] at h
    obtain rfl := DnsEffect.Lib.ok_inj h
    exact .done hng
  | succ n ih =>
    intro q left r hl h
    have hpos : left > 0#usize := by scalar_tac
    rw [table.drop_where_loop] at h
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨⟨o, q1⟩, hpop, h⟩ := DnsEffect.Lib.bind_ok_inv h
    obtain ⟨q2, hm, h⟩ := DnsEffect.Lib.bind_ok_inv h
    obtain ⟨left1, hl1, h⟩ := DnsEffect.Lib.bind_ok_inv h
    have rest := ih q2 left1 r (by have := usize_pred_val hpos hl1; omega) h
    cases o with
    | none =>
      obtain rfl := DnsEffect.Lib.ok_inj hm
      exact .empty hpos hpop hl1 rest
    | some x =>
      obtain ⟨b, hx, hm⟩ := DnsEffect.Lib.bind_ok_inv hm
      cases b with
      | true =>
        simp only [↓reduceIte] at hm
        obtain rfl := DnsEffect.Lib.ok_inj hm
        exact .drop hpos hpop hx hl1 rest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨⟨u, q3⟩, hpush, hm⟩ := DnsEffect.Lib.bind_ok_inv hm
        obtain rfl := DnsEffect.Lib.ok_inj hm
        exact .keep hpos hpop hx hpush hl1 rest

private theorem walk_loop (inst : table.Test K T) (test : K)
    {q : fictionet_core.queue.Queue T N} {left : Usize} {r : fictionet_core.queue.Queue T N}
    (w : DropWalk inst test q left r) : table.drop_where_loop inst q test left = ok r := by
  induction w with
  | done stop => rw [table.drop_where_loop]; simp [stop]
  | empty more pop next _ ih => rw [table.drop_where_loop]; simp [more, pop, next, ih]
  | drop more pop picked next _ ih => rw [table.drop_where_loop]; simp [more, pop, picked, next, ih]
  | keep more pop passed push next _ ih =>
    rw [table.drop_where_loop]; simp [more, pop, passed, push, next, ih]

/-- The effect of `table::drop_where`: a walk of `len` rounds over the queue. -/
theorem drop_where_effect (inst : table.Test K T) (q : fictionet_core.queue.Queue T N) (test : K)
    (r : fictionet_core.queue.Queue T N) :
    table.drop_where inst q test = ok r ↔ DropWalk inst test q q.len r := by
  simp only [table.drop_where, DnsEffect.Queue.len_eq, bind_ok]
  exact ⟨loop_walk inst test _ q q.len r rfl, walk_loop inst test⟩

/-- A walk with `left` rounds over a queue holding `zs` tested each of the
first `left` items. -/
private theorem walk_tests (inst : table.Test K T) (test : K)
    {q : fictionet_core.queue.Queue T N} {left : Usize} {r : fictionet_core.queue.Queue T N}
    (w : DropWalk inst test q left r) :
    ∀ zs, QueueProofs.Holds q zs → left.val ≤ zs.length →
      ∀ x ∈ zs.take left.val, ∃ b, inst.test test x = ok b := by
  induction w with
  | done stop =>
    intro zs _ _ x hx
    have : ¬ 0 < _ := stop
    simp at this; simp [this] at hx
  | empty more pop next _ =>
    intro zs hh hle
    exact (pop_none hh pop (by scalar_tac)).elim
  | drop more pop picked next _ ih =>
    intro zs hh hle y hy
    obtain ⟨rest, rfl, hh1⟩ := pop_some hh pop
    rw [usize_pred_val more next] at hle hy
    rw [List.take_succ_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨true, picked⟩
    · exact ih rest hh1 (by simp at hle; omega) y hy
  | keep more pop passed push next _ ih =>
    intro zs hh hle y hy
    obtain ⟨rest, rfl, hh1⟩ := pop_some hh pop
    have hcap := holds_cap hh
    have hh2 := push_holds hh1 (by simp at hcap; omega) push
    rw [usize_pred_val more next] at hle hy
    rw [List.take_succ_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨false, passed⟩
    · refine ih _ hh2 (by simp at hle ⊢; omega) y ?_
      rw [List.take_append_of_le_length (by simp at hle; omega)]; exact hy

/-- A walk with `left` rounds over a queue holding `zs`, for a test that
answers `p` on the first `left` items: those `p` does not pick go to the
back, in order. -/
private theorem walk_holds (inst : table.Test K T) (test : K) (p : T → Bool)
    {q : fictionet_core.queue.Queue T N} {left : Usize} {r : fictionet_core.queue.Queue T N}
    (w : DropWalk inst test q left r) :
    ∀ zs, QueueProofs.Holds q zs → left.val ≤ zs.length →
      (∀ x ∈ zs.take left.val, inst.test test x = ok (p x)) →
      QueueProofs.Holds r (zs.drop left.val ++ (zs.take left.val).filter (fun x => !p x)) := by
  induction w with
  | done stop =>
    intro zs hh _ _
    have : ¬ 0 < _ := stop
    simp at this; simpa [this] using hh
  | empty more pop next _ =>
    intro zs hh hle _
    exact (pop_none hh pop (by scalar_tac)).elim
  | drop more pop picked next _ ih =>
    intro zs hh hle htest
    obtain ⟨rest, rfl, hh1⟩ := pop_some hh pop
    rw [usize_pred_val more next] at hle htest ⊢
    rw [List.take_succ_cons] at htest ⊢
    have hx := htest _ List.mem_cons_self
    rw [picked] at hx
    have hp := (DnsEffect.Lib.ok_inj hx).symm
    have h' := ih rest hh1 (by simp at hle; omega) (fun y hy => htest y (by simp [hy]))
    simpa [List.drop_succ_cons, hp] using h'
  | keep more pop passed push next _ ih =>
    intro zs hh hle htest
    obtain ⟨rest, rfl, hh1⟩ := pop_some hh pop
    have hcap := holds_cap hh
    have hh2 := push_holds hh1 (by simp at hcap; omega) push
    rw [usize_pred_val more next] at hle htest ⊢
    rw [List.take_succ_cons] at htest ⊢
    have hx := htest _ List.mem_cons_self
    rw [passed] at hx
    have hp := (DnsEffect.Lib.ok_inj hx).symm
    have hlenR := hle
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlenR
    have h' := ih _ hh2 (by simp at hle ⊢; omega)
      (fun y hy => htest y (by rw [List.take_append_of_le_length hlenR] at hy; simp [hy]))
    rw [List.drop_append_of_le_length hlenR, List.take_append_of_le_length hlenR,
      List.append_assoc] at h'
    simpa [List.drop_succ_cons, hp] using h'

/-- A test that answers `p` on the first `k` items gives a walk of `k`
rounds. -/
private theorem walk_total (inst : table.Test K T) (test : K) (p : T → Bool) :
    ∀ (k : Nat) (left : Usize) (q : fictionet_core.queue.Queue T N) (zs : List T),
      left.val = k → k ≤ zs.length → QueueProofs.Holds q zs →
      (∀ x ∈ zs.take k, inst.test test x = ok (p x)) →
      ∃ r, DropWalk inst test q left r := by
  intro k
  induction k with
  | zero =>
    intro left q _ hl _ _ _
    exact ⟨q, .done (by scalar_tac)⟩
  | succ k ih =>
    intro left q zs hl hle hh htest
    have hpos : left > 0#usize := by scalar_tac
    cases zs with
    | nil => simp at hle
    | cons x rest =>
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      simp only [List.tail_cons, List.head?_cons] at hpop hh1
      obtain ⟨left1, hleft1, hv⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
      have hl1 : left1.val = k := by simp at hv; omega
      have hx := htest x (by simp)
      cases hp : p x with
      | true =>
        obtain ⟨r, w⟩ := ih left1 q1 rest hl1 (by simp at hle; omega) hh1
          (fun y hy => htest y (by simp [List.take_succ_cons, hy]))
        exact ⟨r, .drop hpos hpop (by rw [hx, hp]) hleft1 w⟩
      | false =>
        obtain ⟨u, q2, hpush, _⟩ := QueueProofs.push_spec q1 rest hh1 x
        have hcap := holds_cap hh
        have hh2 := push_holds hh1 (by simp at hcap; omega) hpush
        have hlenR : k ≤ rest.length := by simp at hle; omega
        obtain ⟨r, w⟩ := ih left1 q2 (rest ++ [x]) hl1 (by simp; omega) hh2
          (fun y hy => htest y (by
            rw [List.take_append_of_le_length hlenR] at hy; simp [List.take_succ_cons, hy]))
        exact ⟨r, .keep hpos hpop (by rw [hx, hp]) hpush hleft1 w⟩

/-- A run on a queue holding `xs` tested every item of `xs`, and every test
answered. -/
theorem DropWalk.tests {inst : table.Test K T} {test : K} {q r : fictionet_core.queue.Queue T N}
    (w : DropWalk inst test q q.len r) {xs : List T} (hh : QueueProofs.Holds q xs) :
    ∃ p : T → Bool, ∀ x ∈ xs, inst.test test x = ok (p x) := by
  classical
  have ht := walk_tests inst test w xs hh (by rw [hh.1])
  rw [hh.1, List.take_length] at ht
  refine ⟨fun x => if hx : x ∈ xs then Classical.choose (ht x hx) else false, fun x hx => ?_⟩
  simp only [hx, ↓reduceDIte]
  exact Classical.choose_spec (ht x hx)

/-- A run on a queue holding `xs`, for a test that answers `p` on `xs`:
the queue holds the items `p` does not pick, in order. -/
theorem DropWalk.holds {inst : table.Test K T} {test : K} {q r : fictionet_core.queue.Queue T N}
    (w : DropWalk inst test q q.len r) {xs : List T} (hh : QueueProofs.Holds q xs)
    {p : T → Bool} (htest : ∀ x ∈ xs, inst.test test x = ok (p x)) :
    QueueProofs.Holds r (xs.filter (fun x => !p x)) := by
  have h := walk_holds inst test p w xs hh (by rw [hh.1])
    (by rw [hh.1, List.take_length]; exact htest)
  simpa [hh.1] using h

/-- A test that answers `p` on every item of a queue holding `xs` gives a
run. -/
theorem DropWalk.total (inst : table.Test K T) (test : K) {q : fictionet_core.queue.Queue T N}
    {xs : List T} (hh : QueueProofs.Holds q xs) {p : T → Bool}
    (htest : ∀ x ∈ xs, inst.test test x = ok (p x)) :
    ∃ r, DropWalk inst test q q.len r :=
  walk_total inst test p xs.length q.len q xs hh.1 (le_refl _) hh
    (by rw [List.take_length]; exact htest)


/-- `drop_where` puts back only items it took out, whatever the test answers. -/
theorem drop_where_sub (inst : table.Test K T) (q : fictionet_core.queue.Queue T N) (test : K)
    (xs : List T) (hh : QueueProofs.Holds q xs) (q' : fictionet_core.queue.Queue T N)
    (h : table.drop_where inst q test = ok q') :
    ∃ ys, QueueProofs.Holds q' ys ∧ ∀ y ∈ ys, y ∈ xs := by
  have w := (drop_where_effect inst q test q').mp h
  obtain ⟨p, htest⟩ := w.tests hh
  exact ⟨_, w.holds hh htest, fun y hy => (List.mem_filter.mp hy).1⟩

end DnsEffect.Table
