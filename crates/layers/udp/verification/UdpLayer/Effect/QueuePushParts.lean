import FictionetLayerUdp.Groups.Queue_put
import UdpLayer.Effect.Total
import UdpLayer.Effect.WrapSlot
import UdpLayer.Effect.QueuePlace
import UdpLayer.Effect.QueuePut
import Library
import FictionetLayerUdp.Groups.Queue_push_parts

/-! # `Queue::push_parts`, the one place proofs read it

`Queue::push_parts` checks the combined length of `first` and `second` with
`total`, finds a payload offset with `Queue::place`, copies both parts with
`Queue::put`, wraps the next metadata slot with `wrap_slot`, and writes the
updated metadata entry and tail.

`queue_push_parts_effect` states its run as `QueuePushPartsRun`. This is the only file that
unfolds `Queue.push_parts`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Sizing and placement phase of `Queue::push_parts` when room is found. -/
inductive QueuePushPlacement {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (q : Queue M P) (first second : Slice U8) : Usize → Usize → Prop
  | mk {s_pay : Slice U8} {len at_ : Usize}
      (pay_ref : refP.as_ref q.payload = ok s_pay)
      (total_run : TotalRun (Slice.len s_pay) (Slice.len first) (Slice.len second) (some len))
      (place_run : QueuePlaceRun refM refP q len (some at_)) :
      QueuePushPlacement refM refP q first second len at_

/-- Copying both parts into `q` starting at `at_`. -/
inductive QueuePushWrites {M P : Type}
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (at_ : Usize) (first second : Slice U8) :
    Usize → Queue M P → Prop
  | mk {next next1 : Usize} {q1 q2 : Queue M P}
      (put_first : QueuePutRun mutP q at_ first next q1)
      (put_second : QueuePutRun mutP q1 next second next1 q2) :
      QueuePushWrites mutP q at_ first second next1 q2

/-- Computing the destination metadata ring slot in `Queue::push_parts`. -/
inductive QueuePushSlot {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (q : Queue M P) : Usize → Prop
  | mk {s_meta : Slice Meta} {idx slot : Usize}
      (meta_ref : refM.as_ref q.meta = ok s_meta)
      (add_idx : q.start + q.len = ok idx)
      (wrap_run : WrapSlotRun idx (Slice.len s_meta) slot) :
      QueuePushSlot refM q slot

/-- Updating the metadata slice and length counter after copying payload parts. -/
inductive QueuePushMeta {M P : Type}
    (mutM : core.convert.AsMut M (Slice Meta))
    (q : Queue M P) (slot at_ len : Usize) (m : Meta) : M → Usize → Prop
  | mk {s_meta s_meta' : Slice Meta} {as_mut_back : Slice Meta → M} {meta' : M} {new_len : Usize}
      (meta_mut : mutM.as_mut q.meta = ok (s_meta, as_mut_back))
      (update : Slice.update s_meta slot { m with offset := at_, len } = ok s_meta')
      (inc_len : q.len + 1#usize = ok new_len)
      (meta_eq : meta' = as_mut_back s_meta' := by rfl) :
      QueuePushMeta mutM q slot at_ len m meta' new_len

/-- Committing the ring slot, updated metadata, new length, and new tail. -/
inductive QueuePushCommit {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (q : Queue M P) (at_ len next1 : Usize) (m : Meta) : Queue M P → Prop
  | mk {slot new_len : Usize} {meta' : M}
      (slot_run : QueuePushSlot refM q slot)
      (meta_run : QueuePushMeta mutM q slot at_ len m meta' new_len) :
      QueuePushCommit refM mutM q at_ len next1 m
        { q with «meta» := meta', len := new_len, tail := next1 }

/-- What a run of `Queue::push_parts` answers. -/
inductive QueuePushPartsRun {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (m : Meta) (first second : Slice U8) :
    Bool → Queue M P → Prop
  /-- The combined length exceeds payload capacity. -/
  | total_none {s_pay : Slice U8}
      (pay_ref : refP.as_ref q.payload = ok s_pay)
      (total_run : TotalRun (Slice.len s_pay) (Slice.len first) (Slice.len second) none) :
      QueuePushPartsRun refM mutM refP mutP q m first second false q
  /-- `total` fits, but `Queue::place` finds no room. -/
  | place_none {s_pay : Slice U8} {len : Usize}
      (pay_ref : refP.as_ref q.payload = ok s_pay)
      (total_run : TotalRun (Slice.len s_pay) (Slice.len first) (Slice.len second) (some len))
      (place_run : QueuePlaceRun refM refP q len none) :
      QueuePushPartsRun refM mutM refP mutP q m first second false q
  /-- Existing runs wrap when needed, both parts are copied and the metadata entry is recorded. -/
  | pushed {len at_ next1 : Usize} {ready q2 q' : Queue M P}
      (placement : QueuePushPlacement refM refP q first second len at_)
      (wrap : (if at_ < q.tail then Queue.wrap_runs refM mutM refP mutP q else ok q) = ok ready)
      (writes : QueuePushWrites mutP ready at_ first second next1 q2)
      (commit : QueuePushCommit refM mutM q2 at_ len next1 m q') :
      QueuePushPartsRun refM mutM refP mutP q m first second true q'

theorem queue_push_parts_to_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q' : Queue M P} {m : Meta} {first second : Slice U8} {ok_flag : Bool}
    (h : Queue.push_parts refM mutM refP mutP q m first second = ok (ok_flag, q')) :
    QueuePushPartsRun refM mutM refP mutP q m first second ok_flag q' := by
  unfold Queue.push_parts at h
  obtain ⟨s_pay, hpay, h1⟩ := Library.bind_ok_inv h
  obtain ⟨o_tot, htot, h2⟩ := Library.bind_ok_inv h1
  have hrtot := total_to_run htot
  cases o_tot with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact .total_none hpay hrtot
  | some len =>
    obtain ⟨o_place, hplace, h3⟩ := Library.bind_ok_inv h2
    have hrplace := queue_place_to_run hplace
    cases o_place with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      exact .place_none hpay hrtot hrplace
    | some at_ =>
      obtain ⟨ready, hwrap_runs, h3'⟩ := Library.bind_ok_inv h3
      obtain ⟨⟨next, q1⟩, hput1, h4⟩ := Library.bind_ok_inv h3'
      have hrput1 := queue_put_to_run hput1
      simp only [uncurry_apply_pair] at h4
      obtain ⟨⟨next1, q2⟩, hput2, h5⟩ := Library.bind_ok_inv h4
      have hrput2 := queue_put_to_run hput2
      simp only [uncurry_apply_pair] at h5
      obtain ⟨s_meta, hmeta, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨idx, hidx, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨slot, hwrap, h8⟩ := Library.bind_ok_inv h7
      have hrwrap := wrap_slot_to_run hwrap
      obtain ⟨⟨s_meta2, back⟩, hmut, h9⟩ := Library.bind_ok_inv h8
      simp only [uncurry_apply_pair] at h9
      obtain ⟨s_meta3, hupd, h10⟩ := Library.bind_ok_inv h9
      obtain ⟨new_len, hinc, hret⟩ := Library.bind_ok_inv h10
      simp only [Result.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨rfl, rfl⟩ := hret
      exact .pushed (.mk hpay hrtot hrplace) hwrap_runs (.mk hrput1 hrput2)
        (.mk (.mk hmeta hidx hrwrap) (.mk hmut hupd hinc))

private theorem writes_eval {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q2 : Queue M P} {at_ next1 : Usize} {first second : Slice U8} {α : Type}
    {f : Usize → Queue M P → Result α}
    (h : QueuePushWrites mutP q at_ first second next1 q2) :
    (do
      let (next, self1) ← Queue.put refM mutM refP mutP q at_ first
      let (n1, self2) ← Queue.put refM mutM refP mutP self1 next second
      f n1 self2) = f next1 q2 := by
  match h with
  | .mk (put_first := h1) (put_second := h2) =>
    rw [queue_put_of_run h1, bind_ok]
    simp only [uncurry_apply_pair]
    rw [queue_put_of_run h2, bind_ok]
    simp only [uncurry_apply_pair]

private theorem slot_eval {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {q : Queue M P} {slot : Usize} {α : Type} {f : Usize → Result α}
    (h : QueuePushSlot refM q slot) :
    (do
      let s1 ← refM.as_ref q.meta
      let entries := Slice.len s1
      let i2 ← q.start + q.len
      let sl ← wrap_slot i2 entries
      f sl) = f slot := by
  match h with
  | .mk (meta_ref := hm) (add_idx := ha) (wrap_run := hw) =>
    rw [hm, bind_ok]
    dsimp only
    rw [ha, bind_ok, wrap_slot_of_run hw, bind_ok]

private theorem meta_eval {M P : Type}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {q : Queue M P} {slot at_ len new_len next1 : Usize} {m : Meta} {meta' : M}
    (h : QueuePushMeta mutM q slot at_ len m meta' new_len) :
    (do
      let (s2, as_mut_back) ← mutM.as_mut q.meta
      let s3 ← Slice.update s2 slot { m with offset := at_, len }
      let i3 ← q.len + 1#usize
      let t := as_mut_back s3
      ok (true, { q with «meta» := t, len := i3, tail := next1 })) =
      ok (true, { q with «meta» := meta', len := new_len, tail := next1 }) := by
  match h with
  | .mk (meta_mut := hm) (update := hu) (inc_len := hi) (meta_eq := hme) =>
    subst hme
    rw [hm, bind_ok]
    simp only [uncurry_apply_pair]
    rw [hu, bind_ok, hi, bind_ok]

private theorem commit_eval {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {q q' : Queue M P} {at_ len next1 : Usize} {m : Meta}
    (h : QueuePushCommit refM mutM q at_ len next1 m q') :
    (do
      let s1 ← refM.as_ref q.meta
      let entries := Slice.len s1
      let i2 ← q.start + q.len
      let slot ← wrap_slot i2 entries
      let (s2, as_mut_back) ← mutM.as_mut q.meta
      let s3 ← Slice.update s2 slot { m with offset := at_, len }
      let i3 ← q.len + 1#usize
      let t := as_mut_back s3
      ok (true, { q with «meta» := t, len := i3, tail := next1 })) = ok (true, q') := by
  match h with
  | .mk (slot_run := hslot) (meta_run := hmeta) =>
    exact Eq.trans (slot_eval hslot) (meta_eval hmeta)

private theorem placement_eval {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q : Queue M P} {first second : Slice U8} {len at_ : Usize}
    {f : Usize → Usize → Result (Bool × Queue M P)}
    (h : QueuePushPlacement refM refP q first second len at_) :
    (do
      let s ← refP.as_ref q.payload
      let capacity := Slice.len s
      let i := Slice.len first
      let i1 := Slice.len second
      let o ← fictionet_layer_udp.total capacity i i1
      match o with
      | none => ok (false, q)
      | some l => do
        let o1 ← Queue.place refM mutM refP mutP q l
        match o1 with
        | none => ok (false, q)
        | some a => f l a) = f len at_ := by
  match h with
  | .mk (pay_ref := hp) (total_run := ht) (place_run := hpl) =>
    rw [hp, bind_ok]
    dsimp only
    rw [total_of_run ht, bind_ok]
    dsimp only
    rw [queue_place_of_run hpl, bind_ok]

theorem queue_push_parts_of_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q' : Queue M P} {m : Meta} {first second : Slice U8} {ok_flag : Bool}
    (run : QueuePushPartsRun refM mutM refP mutP q m first second ok_flag q') :
    Queue.push_parts refM mutM refP mutP q m first second = ok (ok_flag, q') := by
  unfold Queue.push_parts
  match run with
  | .total_none (pay_ref := hpay) (total_run := htot) =>
    rw [hpay, bind_ok]
    dsimp only
    rw [total_of_run htot, bind_ok]
  | .place_none (pay_ref := hpay) (total_run := htot) (place_run := hplace) =>
    rw [hpay, bind_ok]
    dsimp only
    rw [total_of_run htot, bind_ok]
    dsimp only
    rw [queue_place_of_run hplace, bind_ok]
  | .pushed (placement := hpl) (wrap := hwr) (writes := hw) (commit := hc) =>
    refine Eq.trans (placement_eval hpl) ?_
    dsimp only
    rw [hwr, bind_ok]
    exact Eq.trans (writes_eval hw) (commit_eval hc)

/-- `Queue::push_parts` returns `(ok_flag, q')` if and only if a `QueuePushPartsRun` yields it. -/
theorem queue_push_parts_effect {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (q q' : Queue M P) (m : Meta) (first second : Slice U8) (ok_flag : Bool) :
    Queue.push_parts refM mutM refP mutP q m first second = ok (ok_flag, q') ↔
      QueuePushPartsRun refM mutM refP mutP q m first second ok_flag q' :=
  ⟨queue_push_parts_to_run, queue_push_parts_of_run⟩

end UdpEffect
