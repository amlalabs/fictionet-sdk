import FictionetLayerUdp.Groups.Queue
import Library

/-! # `Queue::place`, the one place proofs read it

`Queue::place` chooses the payload offset for a new entry of `len` octets in a
ring queue, or returns `none` when the entry ring or payload buffer has no
contiguous room.

`queue_place_effect` states its run as `QueuePlaceRun`. This is the only file that unfolds `Queue.place`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Borrowing the payload and entry slices of a queue. -/
inductive QueueViews {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (q : Queue M P) : Slice Meta → Slice U8 → Prop
  | mk {s_meta : Slice Meta} {s_pay : Slice U8}
      (pay_ref : refP.as_ref q.payload = ok s_pay)
      (meta_ref : refM.as_ref q.meta = ok s_meta) :
      QueueViews refM refP q s_meta s_pay

/-- Placement decision for a non-empty queue given its payload capacity, tail,
head offset, and requested length. The length is any number: the call compares it
with the room and makes no sum of it. -/
inductive QueuePlaceNonempty (capacity tail head_off len : Usize) : Option Usize → Prop
  /-- Tail is at or past the head and the run ends inside `capacity`. -/
  | tail_ge_fits
      (ge : tail ≥ head_off)
      (fits : tail.val + len.val ≤ capacity.val) :
      QueuePlaceNonempty capacity tail head_off len (some tail)
  /-- Tail is past the head, the run does not fit at the end, and wraps to `0` before `head_off`. -/
  | tail_ge_wrap
      (ge : tail ≥ head_off)
      (inside : tail ≤ capacity)
      (over : capacity.val < tail.val + len.val)
      (wrap : len < head_off) :
      QueuePlaceNonempty capacity tail head_off len (some 0#usize)
  /-- Tail is past the head and neither the end nor the front has room. -/
  | tail_ge_full
      (ge : tail ≥ head_off)
      (inside : tail ≤ capacity)
      (over : capacity.val < tail.val + len.val)
      (no_wrap : ¬ len < head_off) :
      QueuePlaceNonempty capacity tail head_off len none
  /-- Tail is before the head and the run ends before `head_off`. -/
  | tail_lt_fits
      (lt : ¬ tail ≥ head_off)
      (fits : tail.val + len.val < head_off.val) :
      QueuePlaceNonempty capacity tail head_off len (some tail)
  /-- Tail is before the head and the run reaches or passes `head_off`. -/
  | tail_lt_full
      (lt : ¬ tail ≥ head_off)
      (no_fit : head_off.val ≤ tail.val + len.val) :
      QueuePlaceNonempty capacity tail head_off len none

/-- Body outcomes of `Queue::place` once the slices are borrowed. -/
inductive QueuePlaceBody {M P : Type} (s_meta : Slice Meta) (s_pay : Slice U8)
    (q : Queue M P) (len : Usize) : Option Usize → Prop
  /-- The metadata ring is full. -/
  | full (ring_full : q.len = Slice.len s_meta) :
      QueuePlaceBody s_meta s_pay q len none
  /-- The queue is empty and `len` fits in payload capacity. -/
  | empty_fits
      (not_full : q.len ≠ Slice.len s_meta)
      (is_empty : q.len = 0#usize)
      (fits : len ≤ Slice.len s_pay) :
      QueuePlaceBody s_meta s_pay q len (some 0#usize)
  /-- The queue is empty and `len` exceeds payload capacity. -/
  | empty_full
      (not_full : q.len ≠ Slice.len s_meta)
      (is_empty : q.len = 0#usize)
      (over : ¬ len ≤ Slice.len s_pay) :
      QueuePlaceBody s_meta s_pay q len none
  /-- The queue has at least one entry; placement compares `tail` against the head entry's offset. -/
  | nonempty {m : Meta} {out : Option Usize}
      (not_full : q.len ≠ Slice.len s_meta)
      (not_empty : q.len ≠ 0#usize)
      (head_entry : Slice.index_usize s_meta q.start = ok m)
      (decision : QueuePlaceNonempty (Slice.len s_pay) q.tail m.offset len out) :
      QueuePlaceBody s_meta s_pay q len out

/-- What a run of `Queue::place` answers. -/
inductive QueuePlaceRun {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (q : Queue M P) (len : Usize) : Option Usize → Prop
  | mk {s_meta : Slice Meta} {s_pay : Slice U8} {out : Option Usize}
      (views : QueueViews refM refP q s_meta s_pay)
      (body : QueuePlaceBody s_meta s_pay q len out) :
      QueuePlaceRun refM refP q len out

/-- What `Queue::place` does on a non-empty queue, once the head entry is read. -/
private def placeNonempty (cap tail off len : Usize) : Result (Option Usize) :=
  if tail ≥ off then do
    let i ← cap - tail
    if len ≤ i then ok (some tail)
    else if len < off then ok (some 0#usize) else ok none
  else do
    let i ← off - tail
    if len < i then ok (some tail) else ok none

private theorem place_nonempty_run {cap tail off len : Usize} {out : Option Usize}
    (h : placeNonempty cap tail off len = ok out) : QueuePlaceNonempty cap tail off len out := by
  unfold placeNonempty at h
  split at h
  · rename_i ge
    obtain ⟨room, sub, h⟩ := Library.bind_ok_inv h
    obtain ⟨inside, value⟩ := Library.sub_ok_val sub
    split at h
    · rename_i fits
      have : len.val ≤ room.val := fits
      obtain rfl := Library.ok_inj h
      exact .tail_ge_fits ge (by omega)
    · rename_i over
      have : ¬ len.val ≤ room.val := over
      split at h
      · rename_i wrap
        obtain rfl := Library.ok_inj h
        exact .tail_ge_wrap ge inside (by omega) wrap
      · rename_i noWrap
        obtain rfl := Library.ok_inj h
        exact .tail_ge_full ge inside (by omega) noWrap
  · rename_i lt
    obtain ⟨room, sub, h⟩ := Library.bind_ok_inv h
    obtain ⟨inside, value⟩ := Library.sub_ok_val sub
    split at h
    · rename_i fits
      have : len.val < room.val := fits
      obtain rfl := Library.ok_inj h
      exact .tail_lt_fits lt (by omega)
    · rename_i noFit
      have : ¬ len.val < room.val := noFit
      obtain rfl := Library.ok_inj h
      exact .tail_lt_full lt (by omega)

theorem queue_place_to_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q : Queue M P} {len : Usize} {out : Option Usize}
    (h : Queue.place refM mutM refP mutP q len = ok out) :
    QueuePlaceRun refM refP q len out := by
  unfold Queue.place at h
  obtain ⟨s_pay, hpay, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s_meta, hmeta, h2⟩ := Library.bind_ok_inv h1
  by_cases hfull : q.len = Slice.len s_meta
  · simp only [hfull, ↓reduceIte, Result.ok.injEq] at h2
    subst h2
    exact .mk (.mk hpay hmeta) (.full hfull)
  · simp only [hfull, ↓reduceIte] at h2
    by_cases hzero : q.len = 0#usize
    · simp only [hzero, ↓reduceIte] at h2
      by_cases hfits : len ≤ Slice.len s_pay
      · simp only [hfits, ↓reduceIte, Result.ok.injEq] at h2
        subst h2
        exact .mk (.mk hpay hmeta) (.empty_fits hfull hzero hfits)
      · simp only [hfits, ↓reduceIte, Result.ok.injEq] at h2
        subst h2
        exact .mk (.mk hpay hmeta) (.empty_full hfull hzero hfits)
    · simp only [hzero, ↓reduceIte] at h2
      obtain ⟨m, hm, h3⟩ := Library.bind_ok_inv h2
      exact .mk (.mk hpay hmeta) (.nonempty hfull hzero hm (place_nonempty_run h3))

private theorem place_nonempty_eval {cap tail off len : Usize} {out : Option Usize}
    (h : QueuePlaceNonempty cap tail off len out) : placeNonempty cap tail off len = ok out := by
  unfold placeNonempty
  cases h with
  | tail_ge_fits hge hfit =>
    obtain ⟨room, hsub, hval⟩ := Library.ok_of_spec (Usize.sub_spec (x := cap) (y := tail) (by omega))
    have hle : len ≤ room := by show len.val ≤ room.val; omega
    simp only [hge, hsub, hle, bind_ok, ↓reduceIte]
  | tail_ge_wrap hge inside hover hwrap =>
    obtain ⟨room, hsub, hval⟩ := Library.ok_of_spec (Usize.sub_spec (x := cap) (y := tail) inside)
    have hle : ¬ len ≤ room := by show ¬ len.val ≤ room.val; omega
    simp only [hge, hsub, hle, hwrap, bind_ok, ↓reduceIte]
  | tail_ge_full hge inside hover hnw =>
    obtain ⟨room, hsub, hval⟩ := Library.ok_of_spec (Usize.sub_spec (x := cap) (y := tail) inside)
    have hle : ¬ len ≤ room := by show ¬ len.val ≤ room.val; omega
    simp only [hge, hsub, hle, hnw, bind_ok, ↓reduceIte]
  | tail_lt_fits hlt hfit =>
    obtain ⟨room, hsub, hval⟩ := Library.ok_of_spec (Usize.sub_spec (x := off) (y := tail) (by omega))
    have hle : len < room := by show len.val < room.val; omega
    simp only [hlt, hsub, hle, bind_ok, ↓reduceIte]
  | tail_lt_full hlt hnf =>
    have before : ¬ off.val ≤ tail.val := hlt
    obtain ⟨room, hsub, hval⟩ := Library.ok_of_spec (Usize.sub_spec (x := off) (y := tail) (by omega))
    have hle : ¬ len < room := by show ¬ len.val < room.val; omega
    simp only [hlt, hsub, hle, bind_ok, ↓reduceIte]

private theorem place_body_eval {M P : Type} {sm : Slice Meta} {sp : Slice U8}
    {q : Queue M P} {len : Usize} {out : Option Usize}
    (h : QueuePlaceBody sm sp q len out) :
    (if q.len = Slice.len sm then ok none
    else if q.len = 0#usize then
      if len ≤ Slice.len sp then ok (some 0#usize) else ok none
    else do
      let m ← Slice.index_usize sm q.start
      placeNonempty (Slice.len sp) q.tail m.offset len) = ok out := by
  match h with
  | .full (ring_full := hf) => simp only [hf, ↓reduceIte]
  | .empty_fits (not_full := hnf) (is_empty := hz) (fits := hle) =>
    rw [ite_eq_right hnf, ite_eq_left hz]
    simp only [hle, ↓reduceIte]
  | .empty_full (not_full := hnf) (is_empty := hz) (over := ho) =>
    rw [ite_eq_right hnf, ite_eq_left hz]
    simp only [ho, ↓reduceIte]
  | .nonempty (not_full := hnf) (not_empty := hnz) (head_entry := hm) (decision := hd) =>
    simp only [hnf, hnz, ↓reduceIte]
    rw [hm, bind_ok]
    exact place_nonempty_eval hd

private theorem queue_views_eval {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {q : Queue M P} {sm : Slice Meta} {sp : Slice U8} {α : Type}
    {f : Slice Meta → Slice U8 → Result α}
    (h : QueueViews refM refP q sm sp) :
    (do
      let s ← refP.as_ref q.payload
      let s1 ← refM.as_ref q.meta
      f s1 s) = f sm sp := by
  match h with
  | .mk (pay_ref := hp) (meta_ref := hm) =>
    rw [hp, bind_ok, hm, bind_ok]

theorem queue_place_of_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q : Queue M P} {len : Usize} {out : Option Usize}
    (run : QueuePlaceRun refM refP q len out) :
    Queue.place refM mutM refP mutP q len = ok out := by
  unfold Queue.place
  match run with
  | .mk (views := hv) (body := hb) =>
    exact Eq.trans (queue_views_eval hv) (place_body_eval hb)

/-- `Queue::place` returns `out` if and only if a `QueuePlaceRun` yields `out`. -/
theorem queue_place_effect {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (len : Usize) (out : Option Usize) :
    Queue.place refM mutM refP mutP q len = ok out ↔
      QueuePlaceRun refM refP q len out :=
  ⟨queue_place_to_run, queue_place_of_run⟩

end UdpEffect
