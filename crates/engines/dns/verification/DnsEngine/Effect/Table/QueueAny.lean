import FictionetEngineDns
import Queue
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Queue.Len
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Queue.Push
import DnsEngine.Effect.Queue.Pop

/-! # `table::queue_any`, the one place proofs read it

`table::queue_any` takes each queued item out and puts it back, once round,
and answers whether the test picked one. `queue_any_effect` states a run as
an `AnyWalk`, round by round; it is the only proof that reads the loop
`table.queue_any_loop`. The facts after it read the walk on a queue holding
`xs`: every item of `xs` was tested (`AnyWalk.tests`); for a test that
answers `p` on them the call answers `xs.any p` (`AnyWalk.found`) and the
queue holds `xs` again (`AnyWalk.holds`); such a test always gives a run
(`AnyWalk.total`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Queue DnsEffect.Lib

set_option autoImplicit false

namespace DnsEffect.Table

variable {T K : Type} {N : Usize}

/-- The rounds of `table::queue_any_loop` from queue `q`, with `found` so far
and `left` rounds to go, to the answer `r`. -/
inductive AnyWalk (inst : table.Test K T) (test : K) :
    fictionet_core.queue.Queue T N → Bool → Usize → Bool × fictionet_core.queue.Queue T N → Prop
  /-- No round left: what was found, and the queue as it is. -/
  | done {q : fictionet_core.queue.Queue T N} {found : Bool} {left : Usize}
      (stop : ¬ left > 0#usize) : AnyWalk inst test q found left (found, q)
  /-- The queue had no item to take. -/
  | empty {q q1 : fictionet_core.queue.Queue T N} {found : Bool} {left left1 : Usize}
      {r : Bool × fictionet_core.queue.Queue T N} (more : left > 0#usize)
      (pop : fictionet_core.queue.Queue.pop q = ok (none, q1)) (next : left - 1#usize = ok left1)
      (rest : AnyWalk inst test q1 found left1 r) : AnyWalk inst test q found left r
  /-- The item was tested and put back at the end. -/
  | item {q q1 q2 : fictionet_core.queue.Queue T N} {x : T} {b found : Bool}
      {u : core.result.Result Unit T} {left left1 : Usize}
      {r : Bool × fictionet_core.queue.Queue T N} (more : left > 0#usize)
      (pop : fictionet_core.queue.Queue.pop q = ok (some x, q1))
      (answer : inst.test test x = ok b)
      (push : fictionet_core.queue.Queue.push q1 x = ok (u, q2))
      (next : left - 1#usize = ok left1)
      (rest : AnyWalk inst test q2 (found || b) left1 r) : AnyWalk inst test q found left r

private theorem loop_walk (inst : table.Test K T) (test : K) :
    ∀ (n : Nat) (q : fictionet_core.queue.Queue T N) (found : Bool) (left : Usize)
      (r : Bool × fictionet_core.queue.Queue T N), left.val = n →
      table.queue_any_loop inst q test found left = ok r → AnyWalk inst test q found left r := by
  intro n
  induction n with
  | zero =>
    intro q found left r hl h
    have hng : ¬ left > 0#usize := by scalar_tac
    rw [table.queue_any_loop] at h
    simp only [hng, ↓reduceIte] at h
    obtain rfl := DnsEffect.Lib.ok_inj h
    exact .done hng
  | succ n ih =>
    intro q found left r hl h
    have hpos : left > 0#usize := by scalar_tac
    rw [table.queue_any_loop] at h
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨⟨o, q1⟩, hpop, h⟩ := DnsEffect.Lib.bind_ok_inv h
    obtain ⟨⟨q2, found1⟩, hm, h⟩ := DnsEffect.Lib.bind_ok_inv h
    obtain ⟨left1, hl1, h⟩ := DnsEffect.Lib.bind_ok_inv h
    have rest := ih q2 found1 left1 r (by have := usize_pred_val hpos hl1; omega) h
    cases o with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hm)
      exact .empty hpos hpop hl1 rest
    | some x =>
      obtain ⟨b, hx, hm⟩ := DnsEffect.Lib.bind_ok_inv hm
      obtain ⟨⟨u, q3⟩, hpush, hm⟩ := DnsEffect.Lib.bind_ok_inv hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (DnsEffect.Lib.ok_inj hm)
      exact .item hpos hpop hx hpush hl1 rest

private theorem walk_loop (inst : table.Test K T) (test : K)
    {q : fictionet_core.queue.Queue T N} {found : Bool} {left : Usize}
    {r : Bool × fictionet_core.queue.Queue T N}
    (w : AnyWalk inst test q found left r) :
    table.queue_any_loop inst q test found left = ok r := by
  induction w with
  | done stop => rw [table.queue_any_loop]; simp [stop]
  | empty more pop next _ ih => rw [table.queue_any_loop]; simp [more, pop, next, ih]
  | item more pop answer push next _ ih =>
    rw [table.queue_any_loop]; simp [more, pop, answer, push, next, ih]

/-- The effect of `table::queue_any`: a walk of `len` rounds over the queue,
from nothing found. -/
theorem queue_any_effect (inst : table.Test K T) (q : fictionet_core.queue.Queue T N) (test : K)
    (r : Bool × fictionet_core.queue.Queue T N) :
    table.queue_any inst q test = ok r ↔ AnyWalk inst test q false q.len r := by
  simp only [table.queue_any, DnsEffect.Queue.len_eq, bind_ok]
  exact ⟨loop_walk inst test _ q false q.len r rfl, walk_loop inst test⟩

/-- A walk with `left` rounds over a queue holding `zs` tested each of the
first `left` items. -/
private theorem walk_tests (inst : table.Test K T) (test : K)
    {q : fictionet_core.queue.Queue T N} {found : Bool} {left : Usize}
    {r : Bool × fictionet_core.queue.Queue T N}
    (w : AnyWalk inst test q found left r) :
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
  | item more pop answer push next _ ih =>
    intro zs hh hle y hy
    obtain ⟨rest, rfl, hh1⟩ := pop_some hh pop
    have hcap := holds_cap hh
    have hh2 := push_holds hh1 (by simp at hcap; omega) push
    rw [usize_pred_val more next] at hle hy
    rw [List.take_succ_cons, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨_, answer⟩
    · refine ih _ hh2 (by simp at hle ⊢; omega) y ?_
      rw [List.take_append_of_le_length (by simp at hle; omega)]; exact hy

/-- What a walk of `k` rounds over `zs` answers, from `found`. -/
private structure Rounds (zs : List T) (k : Nat) (p : T → Bool) (found : Bool)
    (r : Bool × fictionet_core.queue.Queue T N) : Prop where
  found : r.1 = (found || (zs.take k).any p)
  holds : QueueProofs.Holds r.2 (zs.drop k ++ zs.take k)

/-- A walk with `left` rounds over a queue holding `zs`, for a test that
answers `p` on the first `left` items: whether one of them passed, and those
items moved to the back, in order. -/
private theorem walk_rounds (inst : table.Test K T) (test : K) (p : T → Bool)
    {q : fictionet_core.queue.Queue T N} {found : Bool} {left : Usize}
    {r : Bool × fictionet_core.queue.Queue T N}
    (w : AnyWalk inst test q found left r) :
    ∀ zs, QueueProofs.Holds q zs → left.val ≤ zs.length →
      (∀ x ∈ zs.take left.val, inst.test test x = ok (p x)) → Rounds zs left.val p found r := by
  induction w with
  | done stop =>
    intro zs hh _ _
    have : ¬ 0 < _ := stop
    simp at this
    exact { found := by simp [this], holds := by simpa [this] using hh }
  | empty more pop next _ =>
    intro zs hh hle _
    exact (pop_none hh pop (by scalar_tac)).elim
  | item more pop answer push next _ ih =>
    intro zs hh hle htest
    obtain ⟨rest, rfl, hh1⟩ := pop_some hh pop
    have hcap := holds_cap hh
    have hh2 := push_holds hh1 (by simp at hcap; omega) push
    rw [usize_pred_val more next] at hle htest ⊢
    rw [List.take_succ_cons] at htest
    have hx := htest _ List.mem_cons_self
    rw [answer] at hx
    obtain rfl := DnsEffect.Lib.ok_inj hx
    have hlenR := hle
    simp only [List.length_cons, Nat.add_le_add_iff_right] at hlenR
    have h' := ih _ hh2 (by simp at hle ⊢; omega)
      (fun y hy => htest y (by rw [List.take_append_of_le_length hlenR] at hy; simp [hy]))
    have hfound := h'.found
    have hholds := h'.holds
    rw [List.take_append_of_le_length hlenR] at hfound
    rw [List.drop_append_of_le_length hlenR, List.take_append_of_le_length hlenR,
      List.append_assoc, List.singleton_append] at hholds
    exact {
      found := by rw [hfound, List.take_succ_cons, List.any_cons, Bool.or_assoc]
      holds := by simpa [List.drop_succ_cons, List.take_succ_cons] using hholds }

/-- A test that answers `p` on the first `k` items gives a walk of `k`
rounds. -/
private theorem walk_total (inst : table.Test K T) (test : K) (p : T → Bool) :
    ∀ (k : Nat) (left : Usize) (q : fictionet_core.queue.Queue T N) (zs : List T) (found : Bool),
      left.val = k → k ≤ zs.length → QueueProofs.Holds q zs →
      (∀ x ∈ zs.take k, inst.test test x = ok (p x)) →
      ∃ r, AnyWalk inst test q found left r := by
  intro k
  induction k with
  | zero =>
    intro left q _ found hl _ _ _
    exact ⟨_, .done (by scalar_tac)⟩
  | succ k ih =>
    intro left q zs found hl hle hh htest
    have hpos : left > 0#usize := by scalar_tac
    cases zs with
    | nil => simp at hle
    | cons x rest =>
      obtain ⟨q1, hpop, hh1⟩ := QueueProofs.pop_spec q (x :: rest) hh
      simp only [List.tail_cons, List.head?_cons] at hpop hh1
      obtain ⟨left1, hleft1, hv⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
      have hl1 : left1.val = k := by simp at hv; omega
      obtain ⟨u, q2, hpush, _⟩ := QueueProofs.push_spec q1 rest hh1 x
      have hcap := holds_cap hh
      have hh2 := push_holds hh1 (by simp at hcap; omega) hpush
      have hlenR : k ≤ rest.length := by simp at hle; omega
      obtain ⟨r, w⟩ := ih left1 q2 (rest ++ [x]) (found || p x) hl1 (by simp; omega) hh2
        (fun y hy => htest y (by
          rw [List.take_append_of_le_length hlenR] at hy; simp [List.take_succ_cons, hy]))
      exact ⟨r, .item hpos hpop (htest x (by simp)) hpush hleft1 w⟩

/-- A run on a queue holding `xs` tested every item of `xs`, and every test
answered. -/
theorem AnyWalk.tests {inst : table.Test K T} {test : K} {q : fictionet_core.queue.Queue T N}
    {r : Bool × fictionet_core.queue.Queue T N} (w : AnyWalk inst test q false q.len r)
    {xs : List T} (hh : QueueProofs.Holds q xs) :
    ∃ p : T → Bool, ∀ x ∈ xs, inst.test test x = ok (p x) := by
  classical
  have ht := walk_tests inst test w xs hh (by rw [hh.1])
  rw [hh.1, List.take_length] at ht
  refine ⟨fun x => if hx : x ∈ xs then Classical.choose (ht x hx) else false, fun x hx => ?_⟩
  simp only [hx, ↓reduceDIte]
  exact Classical.choose_spec (ht x hx)

/-- A run on a queue holding `xs`, for a test that answers `p` on `xs`:
whether an item of `xs` passes. -/
theorem AnyWalk.found {inst : table.Test K T} {test : K} {q : fictionet_core.queue.Queue T N}
    {r : Bool × fictionet_core.queue.Queue T N} (w : AnyWalk inst test q false q.len r)
    {xs : List T} (hh : QueueProofs.Holds q xs) {p : T → Bool}
    (htest : ∀ x ∈ xs, inst.test test x = ok (p x)) : r.1 = xs.any p := by
  have h := walk_rounds inst test p w xs hh (by rw [hh.1])
    (by rw [hh.1, List.take_length]; exact htest)
  simpa [hh.1] using h.found

/-- A run on a queue holding `xs`, for a test that answers on `xs`: the
queue holds `xs` again. -/
theorem AnyWalk.holds {inst : table.Test K T} {test : K} {q : fictionet_core.queue.Queue T N}
    {r : Bool × fictionet_core.queue.Queue T N} (w : AnyWalk inst test q false q.len r)
    {xs : List T} (hh : QueueProofs.Holds q xs) {p : T → Bool}
    (htest : ∀ x ∈ xs, inst.test test x = ok (p x)) : QueueProofs.Holds r.2 xs := by
  have h := walk_rounds inst test p w xs hh (by rw [hh.1])
    (by rw [hh.1, List.take_length]; exact htest)
  simpa [hh.1] using h.holds

/-- A test that answers `p` on every item of a queue holding `xs` gives a
run. -/
theorem AnyWalk.total (inst : table.Test K T) (test : K) {q : fictionet_core.queue.Queue T N}
    {xs : List T} (hh : QueueProofs.Holds q xs) {p : T → Bool}
    (htest : ∀ x ∈ xs, inst.test test x = ok (p x)) :
    ∃ r, AnyWalk inst test q false q.len r :=
  walk_total inst test p xs.length q.len q xs false hh.1 (le_refl _) hh
    (by rw [List.take_length]; exact htest)

end DnsEffect.Table
