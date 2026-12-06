import FictionetLayerUdp.Groups.Queue_put
import Library

/-! # `Queue::put`, the one place proofs read it

`Queue::put` copies `part` into the queue's payload buffer starting at `at_`,
leaving the queue unchanged when `part` is empty and returning the end offset
and updated queue otherwise.

`queue_put_effect` states its run as `QueuePutRun`, counting one step for the
call plus `part.length + 1` for the slice copy when `part` is non-empty. This
is the only file that unfolds `Queue.put`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Writing a non-empty `part` into `q.payload` at `at_..end_`. -/
inductive QueuePutWrite {M P : Type}
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (at_ : Usize) (part : Slice U8) : Usize → P → Prop
  | mk {end_ : Usize} {s s1 s2 : Slice U8} {payload' : P}
      {as_mut_back : Slice U8 → P} {index_mut_back : Slice U8 → Slice U8}
      (add_end : at_ + Slice.len part = ok end_)
      (pay_mut : mutP.as_mut q.payload = ok (s, as_mut_back))
      (range_mut : core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) s
        { start := at_, «end» := end_ } = ok (s1, index_mut_back))
      (copy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 part = ok s2)
      (payload_eq : payload' = as_mut_back (index_mut_back s2) := by rfl) :
      QueuePutWrite mutP q at_ part end_ payload'

/-- What a run of `Queue::put` answers and the steps it takes. -/
inductive QueuePutRun {M P : Type}
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (at_ : Usize) (part : Slice U8) : Usize → Queue M P → Nat → Prop
  /-- `part` is empty: returns `at_` and leaves `q` unchanged. -/
  | empty (is_empty : core.slice.Slice.is_empty part = ok true) :
      QueuePutRun mutP q at_ part at_ q 1
  /-- `part` is non-empty: copies `part` into `q.payload` at `at_..end_`. -/
  | copy {end_ : Usize} {payload' : P}
      (not_empty : core.slice.Slice.is_empty part = ok false)
      (write : QueuePutWrite mutP q at_ part end_ payload') :
      QueuePutRun mutP q at_ part end_ { q with payload := payload' } (1 + (part.length + 1))

private theorem put_write_det {M P : Type}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q : Queue M P} {at_ : Usize} {part : Slice U8} {e1 e2 : Usize} {p1 p2 : P}
    (r1 : QueuePutWrite mutP q at_ part e1 p1)
    (r2 : QueuePutWrite mutP q at_ part e2 p2) : e1 = e2 ∧ p1 = p2 := by
  match r1 with
  | .mk (add_end := ha1) (pay_mut := hm1) (range_mut := hr1) (copy := hc1) (payload_eq := hp1) =>
    match r2 with
    | .mk (add_end := ha2) (pay_mut := hm2) (range_mut := hr2) (copy := hc2) (payload_eq := hp2) =>
      rw [ha1, Result.ok.injEq] at ha2; subst ha2
      rw [hm1, Result.ok.injEq, Prod.mk.injEq] at hm2
      obtain ⟨rfl, rfl⟩ := hm2
      rw [hr1, Result.ok.injEq, Prod.mk.injEq] at hr2
      obtain ⟨rfl, rfl⟩ := hr2
      rw [hc1, Result.ok.injEq] at hc2; subst hc2
      exact ⟨rfl, hp1.trans hp2.symm⟩

/-- Every run of `Queue::put` produces the same offset, queue, and step count. -/
theorem QueuePutRun.det {M P : Type}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q1 q2 : Queue M P} {at_ e1 e2 : Usize} {part : Slice U8} {s1 s2 : Nat}
    (r1 : QueuePutRun mutP q at_ part e1 q1 s1)
    (r2 : QueuePutRun mutP q at_ part e2 q2 s2) :
    e1 = e2 ∧ q1 = q2 ∧ s1 = s2 := by
  match r1 with
  | .empty (is_empty := he1) =>
    match r2 with
    | .empty .. => exact ⟨rfl, rfl, rfl⟩
    | .copy (not_empty := hne2) .. => rw [he1, Result.ok.injEq] at hne2; cases hne2
  | .copy (not_empty := hne1) (write := hw1) =>
    match r2 with
    | .empty (is_empty := he2) => rw [he2, Result.ok.injEq] at hne1; cases hne1
    | .copy (write := hw2) .. =>
      obtain ⟨rfl, rfl⟩ := put_write_det hw1 hw2
      exact ⟨rfl, rfl, rfl⟩

/-- Exact step count of `Queue::put` on `part`. -/
noncomputable def queuePutSteps (part : Slice U8) : Nat :=
  open Classical in
  if core.slice.Slice.is_empty part = ok true then 1 else 1 + (part.length + 1)

theorem queue_put_to_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q' : Queue M P} {at_ end_ : Usize} {part : Slice U8}
    (h : Queue.put refM mutM refP mutP q at_ part = ok (end_, q')) :
    QueuePutRun mutP q at_ part end_ q' (queuePutSteps part) := by
  unfold Queue.put at h
  obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h
  cases b with
  | true =>
    simp only [↓reduceIte, Result.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [queuePutSteps, hb, ↓reduceIte]
    exact .empty hb
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨e, hadd, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨s, as_mut_back⟩, hmut, h3⟩ := Library.bind_ok_inv h2
    simp only [uncurry_apply_pair] at h3
    obtain ⟨⟨s1, idx_back⟩, hidx, h4⟩ := Library.bind_ok_inv h3
    simp only [uncurry_apply_pair] at h4
    obtain ⟨s2, hcopy, hret⟩ := Library.bind_ok_inv h4
    simp only [Result.ok.injEq, Prod.mk.injEq] at hret
    obtain ⟨rfl, rfl⟩ := hret
    have hne : core.slice.Slice.is_empty part ≠ ok true := by rw [hb]; simp
    simp only [queuePutSteps, hne, ↓reduceIte]
    exact .copy hb (.mk hadd hmut hidx hcopy)

private theorem put_write_eval {M P : Type}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q : Queue M P} {at_ end_ : Usize} {part : Slice U8} {payload' : P}
    (h : QueuePutWrite mutP q at_ part end_ payload') :
    (do
      let i := Slice.len part
      let e ← at_ + i
      let (s, as_mut_back) ← mutP.as_mut q.payload
      let (s1, index_mut_back) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := at_, «end» := e }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 part
      let s3 := index_mut_back s2
      let t := as_mut_back s3
      ok (e, { q with payload := t })) = ok (end_, { q with payload := payload' }) := by
  match h with
  | .mk (add_end := hadd) (pay_mut := hmut) (range_mut := hidx) (copy := hcopy) (payload_eq := hpeq) =>
    subst hpeq
    dsimp only
    rw [hadd, bind_ok, hmut, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hidx, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hcopy, bind_ok]

theorem queue_put_of_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q' : Queue M P} {at_ end_ : Usize} {part : Slice U8} {steps : Nat}
    (run : QueuePutRun mutP q at_ part end_ q' steps) :
    Queue.put refM mutM refP mutP q at_ part = ok (end_, q') := by
  unfold Queue.put
  match run with
  | .empty (is_empty := hb) =>
    rw [hb, bind_ok]
    simp only [↓reduceIte]
  | .copy (not_empty := hb) (write := hw) =>
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact put_write_eval hw

/-- `Queue::put` returns `(end_, q')` if and only if a `QueuePutRun` yields `(end_, q')`. -/
theorem queue_put_effect {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (q q' : Queue M P) (at_ end_ : Usize) (part : Slice U8) :
    Queue.put refM mutM refP mutP q at_ part = ok (end_, q') ↔
      QueuePutRun mutP q at_ part end_ q' (queuePutSteps part) :=
  ⟨queue_put_to_run, queue_put_of_run⟩

end UdpEffect
