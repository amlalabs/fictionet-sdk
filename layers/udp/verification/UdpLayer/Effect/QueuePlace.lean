import FictionetLayerUdp.Groups.Queue
import Library

/-! # `Queue::place`, the one place proofs read it

`Queue::place` chooses the payload offset for a new entry of `len` octets in a
ring queue, or returns `none` when the entry ring or payload buffer has no
contiguous room.

`queue_place_effect` states its run as `QueuePlaceRun`, carrying the one step
the call takes. This is the only file that unfolds `Queue.place`. -/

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
head offset, and requested length. -/
inductive QueuePlaceNonempty (capacity tail head_off len : Usize) : Option Usize → Prop
  /-- Tail is at or past the head and `tail + len` fits in `capacity`. -/
  | tail_ge_fits {end_ : Usize}
      (ge : tail ≥ head_off)
      (add : tail + len = ok end_)
      (fits : end_ ≤ capacity) :
      QueuePlaceNonempty capacity tail head_off len (some tail)
  /-- Tail is past the head, does not fit at the end, and wraps to `0` before `head_off`. -/
  | tail_ge_wrap {end_ : Usize}
      (ge : tail ≥ head_off)
      (add : tail + len = ok end_)
      (over : ¬ end_ ≤ capacity)
      (wrap : len < head_off) :
      QueuePlaceNonempty capacity tail head_off len (some 0#usize)
  /-- Tail is past the head and neither the end nor the front has room. -/
  | tail_ge_full {end_ : Usize}
      (ge : tail ≥ head_off)
      (add : tail + len = ok end_)
      (over : ¬ end_ ≤ capacity)
      (no_wrap : ¬ len < head_off) :
      QueuePlaceNonempty capacity tail head_off len none
  /-- Tail is before the head and `tail + len` stays below `head_off`. -/
  | tail_lt_fits {end_ : Usize}
      (lt : ¬ tail ≥ head_off)
      (add : tail + len = ok end_)
      (fits : end_ < head_off) :
      QueuePlaceNonempty capacity tail head_off len (some tail)
  /-- Tail is before the head and `tail + len` reaches or passes `head_off`. -/
  | tail_lt_full {end_ : Usize}
      (lt : ¬ tail ≥ head_off)
      (add : tail + len = ok end_)
      (no_fit : ¬ end_ < head_off) :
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

/-- What a run of `Queue::place` answers and the step it takes. -/
inductive QueuePlaceRun {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (q : Queue M P) (len : Usize) : Option Usize → Nat → Prop
  | mk {s_meta : Slice Meta} {s_pay : Slice U8} {out : Option Usize}
      (views : QueueViews refM refP q s_meta s_pay)
      (body : QueuePlaceBody s_meta s_pay q len out) :
      QueuePlaceRun refM refP q len out 1

private theorem queue_views_det {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {q : Queue M P} {m1 m2 : Slice Meta} {p1 p2 : Slice U8}
    (r1 : QueueViews refM refP q m1 p1) (r2 : QueueViews refM refP q m2 p2) :
    m1 = m2 ∧ p1 = p2 := by
  match r1 with
  | .mk (pay_ref := hp1) (meta_ref := hm1) =>
    match r2 with
    | .mk (pay_ref := hp2) (meta_ref := hm2) =>
      rw [hp1, Result.ok.injEq] at hp2
      rw [hm1, Result.ok.injEq] at hm2
      exact ⟨hm2, hp2⟩

private theorem place_nonempty_det {cap tail off len : Usize} {o1 o2 : Option Usize}
    (r1 : QueuePlaceNonempty cap tail off len o1)
    (r2 : QueuePlaceNonempty cap tail off len o2) : o1 = o2 := by
  match r1 with
  | .tail_ge_fits (ge := hge1) (add := hadd1) (fits := hle1) =>
    match r2 with
    | .tail_ge_fits .. => rfl
    | .tail_ge_wrap (add := hadd2) (over := hover2) .. | .tail_ge_full (add := hadd2) (over := hover2) .. =>
      rw [hadd1, Result.ok.injEq] at hadd2; subst hadd2; exact absurd hle1 hover2
    | .tail_lt_fits (lt := hlt2) .. | .tail_lt_full (lt := hlt2) .. => exact absurd hge1 hlt2
  | .tail_ge_wrap (ge := hge1) (add := hadd1) (over := hover1) (wrap := hwrap1) =>
    match r2 with
    | .tail_ge_fits (add := hadd2) (fits := hle2) .. =>
      rw [hadd1, Result.ok.injEq] at hadd2; subst hadd2; exact absurd hle2 hover1
    | .tail_ge_wrap .. => rfl
    | .tail_ge_full (no_wrap := hnw2) .. => exact absurd hwrap1 hnw2
    | .tail_lt_fits (lt := hlt2) .. | .tail_lt_full (lt := hlt2) .. => exact absurd hge1 hlt2
  | .tail_ge_full (ge := hge1) (add := hadd1) (over := hover1) (no_wrap := hnw1) =>
    match r2 with
    | .tail_ge_fits (add := hadd2) (fits := hle2) .. =>
      rw [hadd1, Result.ok.injEq] at hadd2; subst hadd2; exact absurd hle2 hover1
    | .tail_ge_wrap (wrap := hwrap2) .. => exact absurd hwrap2 hnw1
    | .tail_ge_full .. => rfl
    | .tail_lt_fits (lt := hlt2) .. | .tail_lt_full (lt := hlt2) .. => exact absurd hge1 hlt2
  | .tail_lt_fits (lt := hlt1) (add := hadd1) (fits := hfit1) =>
    match r2 with
    | .tail_ge_fits (ge := hge2) .. | .tail_ge_wrap (ge := hge2) .. | .tail_ge_full (ge := hge2) .. =>
      exact absurd hge2 hlt1
    | .tail_lt_fits .. => rfl
    | .tail_lt_full (add := hadd2) (no_fit := hnf2) .. =>
      rw [hadd1, Result.ok.injEq] at hadd2; subst hadd2; exact absurd hfit1 hnf2
  | .tail_lt_full (lt := hlt1) (add := hadd1) (no_fit := hnf1) =>
    match r2 with
    | .tail_ge_fits (ge := hge2) .. | .tail_ge_wrap (ge := hge2) .. | .tail_ge_full (ge := hge2) .. =>
      exact absurd hge2 hlt1
    | .tail_lt_fits (add := hadd2) (fits := hfit2) .. =>
      rw [hadd1, Result.ok.injEq] at hadd2; subst hadd2; exact absurd hfit2 hnf1
    | .tail_lt_full .. => rfl

private theorem place_body_det {M P : Type} {sm : Slice Meta} {sp : Slice U8}
    {q : Queue M P} {len : Usize} {o1 o2 : Option Usize}
    (r1 : QueuePlaceBody sm sp q len o1) (r2 : QueuePlaceBody sm sp q len o2) : o1 = o2 := by
  match r1 with
  | .full (ring_full := hf1) =>
    match r2 with
    | .full .. => rfl
    | .empty_fits (not_full := hnf2) .. | .empty_full (not_full := hnf2) .. | .nonempty (not_full := hnf2) .. => exact absurd hf1 hnf2
  | .empty_fits (not_full := hnf1) (is_empty := hz1) (fits := hle1) =>
    match r2 with
    | .full (ring_full := hf2) => exact absurd hf2 hnf1
    | .empty_fits .. => rfl
    | .empty_full (over := ho2) .. => exact absurd hle1 ho2
    | .nonempty (not_empty := hnz2) .. => exact absurd hz1 hnz2
  | .empty_full (not_full := hnf1) (is_empty := hz1) (over := ho1) =>
    match r2 with
    | .full (ring_full := hf2) => exact absurd hf2 hnf1
    | .empty_fits (fits := hle2) .. => exact absurd hle2 ho1
    | .empty_full .. => rfl
    | .nonempty (not_empty := hnz2) .. => exact absurd hz1 hnz2
  | .nonempty (not_full := hnf1) (not_empty := hnz1) (head_entry := hm1) (decision := hd1) =>
    match r2 with
    | .full (ring_full := hf2) => exact absurd hf2 hnf1
    | .empty_fits (is_empty := hz2) .. | .empty_full (is_empty := hz2) .. => exact absurd hz2 hnz1
    | .nonempty (head_entry := hm2) (decision := hd2) .. =>
      rw [hm1, Result.ok.injEq] at hm2
      subst hm2
      exact place_nonempty_det hd1 hd2

/-- Every run of `Queue::place` produces the same offset and step count. -/
theorem QueuePlaceRun.det {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {q : Queue M P} {len : Usize} {o1 o2 : Option Usize} {s1 s2 : Nat}
    (r1 : QueuePlaceRun refM refP q len o1 s1)
    (r2 : QueuePlaceRun refM refP q len o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .mk (views := hv1) (body := hb1) =>
    match r2 with
    | .mk (views := hv2) (body := hb2) =>
      obtain ⟨rfl, rfl⟩ := queue_views_det hv1 hv2
      exact ⟨place_body_det hb1 hb2, rfl⟩

theorem queue_place_to_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q : Queue M P} {len : Usize} {out : Option Usize}
    (h : Queue.place refM mutM refP mutP q len = ok out) :
    QueuePlaceRun refM refP q len out 1 := by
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
      by_cases hge : q.tail ≥ m.offset
      · simp only [hge, ↓reduceIte] at h3
        obtain ⟨end_, hadd, h4⟩ := Library.bind_ok_inv h3
        by_cases hle : end_ ≤ Slice.len s_pay
        · simp only [hle, ↓reduceIte, Result.ok.injEq] at h4
          subst h4
          exact .mk (.mk hpay hmeta) (.nonempty hfull hzero hm (.tail_ge_fits hge hadd hle))
        · simp only [hle, ↓reduceIte] at h4
          by_cases hwrap : len < m.offset
          · simp only [hwrap, ↓reduceIte, Result.ok.injEq] at h4
            subst h4
            exact .mk (.mk hpay hmeta)
              (.nonempty hfull hzero hm (.tail_ge_wrap hge hadd hle hwrap))
          · simp only [hwrap, ↓reduceIte, Result.ok.injEq] at h4
            subst h4
            exact .mk (.mk hpay hmeta)
              (.nonempty hfull hzero hm (.tail_ge_full hge hadd hle hwrap))
      · simp only [hge, ↓reduceIte] at h3
        obtain ⟨end_, hadd, h4⟩ := Library.bind_ok_inv h3
        by_cases hlt : end_ < m.offset
        · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h4
          subst h4
          exact .mk (.mk hpay hmeta) (.nonempty hfull hzero hm (.tail_lt_fits hge hadd hlt))
        · simp only [hlt, ↓reduceIte, Result.ok.injEq] at h4
          subst h4
          exact .mk (.mk hpay hmeta) (.nonempty hfull hzero hm (.tail_lt_full hge hadd hlt))

private theorem place_nonempty_eval {cap tail off len : Usize} {out : Option Usize}
    (h : QueuePlaceNonempty cap tail off len out) :
    (if tail ≥ off then do
      let i ← tail + len
      if i ≤ cap then ok (some tail)
      else if len < off then ok (some 0#usize) else ok none
    else do
      let i ← tail + len
      if i < off then ok (some tail) else ok none) = ok out := by
  match h with
  | .tail_ge_fits (ge := hge) (add := hadd) (fits := hle) =>
    simp only [hge, ↓reduceIte]; rw [hadd, bind_ok]; simp only [hle, ↓reduceIte]
  | .tail_ge_wrap (ge := hge) (add := hadd) (over := hover) (wrap := hwrap) =>
    simp only [hge, ↓reduceIte]; rw [hadd, bind_ok]; simp only [hover, hwrap, ↓reduceIte]
  | .tail_ge_full (ge := hge) (add := hadd) (over := hover) (no_wrap := hnw) =>
    simp only [hge, ↓reduceIte]; rw [hadd, bind_ok]; simp only [hover, hnw, ↓reduceIte]
  | .tail_lt_fits (lt := hlt) (add := hadd) (fits := hfit) =>
    simp only [hlt, ↓reduceIte]; rw [hadd, bind_ok]; simp only [hfit, ↓reduceIte]
  | .tail_lt_full (lt := hlt) (add := hadd) (no_fit := hnf) =>
    simp only [hlt, ↓reduceIte]; rw [hadd, bind_ok]; simp only [hnf, ↓reduceIte]

private theorem place_body_eval {M P : Type} {sm : Slice Meta} {sp : Slice U8}
    {q : Queue M P} {len : Usize} {out : Option Usize}
    (h : QueuePlaceBody sm sp q len out) :
    (if q.len = Slice.len sm then ok none
    else if q.len = 0#usize then
      if len ≤ Slice.len sp then ok (some 0#usize) else ok none
    else do
      let m ← Slice.index_usize sm q.start
      if q.tail ≥ m.offset then do
        let i ← q.tail + len
        if i ≤ Slice.len sp then ok (some q.tail)
        else if len < m.offset then ok (some 0#usize) else ok none
      else do
        let i ← q.tail + len
        if i < m.offset then ok (some q.tail) else ok none) = ok out := by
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
    {q : Queue M P} {len : Usize} {out : Option Usize} {steps : Nat}
    (run : QueuePlaceRun refM refP q len out steps) :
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
      QueuePlaceRun refM refP q len out 1 :=
  ⟨queue_place_to_run, queue_place_of_run⟩

end UdpEffect
