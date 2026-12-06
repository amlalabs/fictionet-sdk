import FictionetLayerUdp.Groups.Queue_put
import UdpLayer.Effect.Total
import UdpLayer.Effect.WrapSlot
import UdpLayer.Effect.QueuePlace
import UdpLayer.Effect.QueuePut
import Library

/-! # `Queue::push_parts`, the one place proofs read it

`Queue::push_parts` checks the combined length of `first` and `second` with
`total`, finds a payload offset with `Queue::place`, copies both parts with
`Queue::put`, wraps the next metadata slot with `wrap_slot`, and writes the
updated metadata entry and tail.

`queue_push_parts_effect` states its run as `QueuePushPartsRun`, summing the
call step with the helpers that outcome runs. This is the only file that
unfolds `Queue.push_parts`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- Sizing and placement phase of `Queue::push_parts` when room is found. -/
inductive QueuePushPlacement {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (q : Queue M P) (first second : Slice U8) : Usize → Usize → Nat → Prop
  | mk {s_pay : Slice U8} {len at_ : Usize} {w_tot w_place : Nat}
      (pay_ref : refP.as_ref q.payload = ok s_pay)
      (total_run : TotalRun (Slice.len s_pay) (Slice.len first) (Slice.len second) (some len) w_tot)
      (place_run : QueuePlaceRun refM refP q len (some at_) w_place) :
      QueuePushPlacement refM refP q first second len at_ (w_tot + w_place)

/-- Copying both parts into `q` starting at `at_`. -/
inductive QueuePushWrites {M P : Type}
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (at_ : Usize) (first second : Slice U8) :
    Usize → Queue M P → Nat → Prop
  | mk {next next1 : Usize} {q1 q2 : Queue M P} {w1 w2 : Nat}
      (put_first : QueuePutRun mutP q at_ first next q1 w1)
      (put_second : QueuePutRun mutP q1 next second next1 q2 w2) :
      QueuePushWrites mutP q at_ first second next1 q2 (w1 + w2)

/-- Computing the destination metadata ring slot in `Queue::push_parts`. -/
inductive QueuePushSlot {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (q : Queue M P) : Usize → Nat → Prop
  | mk {s_meta : Slice Meta} {idx slot : Usize} {w_wrap : Nat}
      (meta_ref : refM.as_ref q.meta = ok s_meta)
      (add_idx : q.start + q.len = ok idx)
      (wrap_run : WrapSlotRun idx (Slice.len s_meta) slot w_wrap) :
      QueuePushSlot refM q slot w_wrap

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
    (q : Queue M P) (at_ len next1 : Usize) (m : Meta) : Queue M P → Nat → Prop
  | mk {slot new_len : Usize} {meta' : M} {w_wrap : Nat}
      (slot_run : QueuePushSlot refM q slot w_wrap)
      (meta_run : QueuePushMeta mutM q slot at_ len m meta' new_len) :
      QueuePushCommit refM mutM q at_ len next1 m
        { q with «meta» := meta', len := new_len, tail := next1 } w_wrap

/-- What a run of `Queue::push_parts` answers and the steps it takes. -/
inductive QueuePushPartsRun {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (m : Meta) (first second : Slice U8) :
    Bool → Queue M P → Nat → Prop
  /-- The combined length exceeds payload capacity. -/
  | total_none {s_pay : Slice U8} {w_tot : Nat}
      (pay_ref : refP.as_ref q.payload = ok s_pay)
      (total_run : TotalRun (Slice.len s_pay) (Slice.len first) (Slice.len second) none w_tot) :
      QueuePushPartsRun refM mutM refP mutP q m first second false q (1 + w_tot)
  /-- `total` fits, but `Queue::place` finds no room. -/
  | place_none {s_pay : Slice U8} {len : Usize} {w_tot w_place : Nat}
      (pay_ref : refP.as_ref q.payload = ok s_pay)
      (total_run : TotalRun (Slice.len s_pay) (Slice.len first) (Slice.len second) (some len) w_tot)
      (place_run : QueuePlaceRun refM refP q len none w_place) :
      QueuePushPartsRun refM mutM refP mutP q m first second false q (1 + w_tot + w_place)
  /-- Both parts are copied and the metadata entry is recorded. -/
  | pushed {len at_ next1 : Usize} {q2 q' : Queue M P} {w_place w_puts w_wrap : Nat}
      (placement : QueuePushPlacement refM refP q first second len at_ w_place)
      (writes : QueuePushWrites mutP q at_ first second next1 q2 w_puts)
      (commit : QueuePushCommit refM mutM q2 at_ len next1 m q' w_wrap) :
      QueuePushPartsRun refM mutM refP mutP q m first second true q' (1 + w_place + w_puts + w_wrap)

private theorem placement_det {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {q : Queue M P} {first second : Slice U8} {l1 l2 a1 a2 : Usize} {w1 w2 : Nat}
    (r1 : QueuePushPlacement refM refP q first second l1 a1 w1)
    (r2 : QueuePushPlacement refM refP q first second l2 a2 w2) :
    l1 = l2 ∧ a1 = a2 ∧ w1 = w2 := by
  match r1 with
  | .mk (pay_ref := hp1) (total_run := ht1) (place_run := hpl1) =>
    match r2 with
    | .mk (pay_ref := hp2) (total_run := ht2) (place_run := hpl2) =>
      rw [hp1, Result.ok.injEq] at hp2; subst hp2
      obtain ⟨hl, rfl⟩ := TotalRun.det ht1 ht2
      cases hl
      obtain ⟨ha, rfl⟩ := QueuePlaceRun.det hpl1 hpl2
      cases ha
      exact ⟨rfl, rfl, rfl⟩

private theorem writes_det {M P : Type}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q1 q2 : Queue M P} {at_ n1 n2 : Usize} {first second : Slice U8} {w1 w2 : Nat}
    (r1 : QueuePushWrites mutP q at_ first second n1 q1 w1)
    (r2 : QueuePushWrites mutP q at_ first second n2 q2 w2) :
    n1 = n2 ∧ q1 = q2 ∧ w1 = w2 := by
  match r1 with
  | .mk (put_first := ha1) (put_second := hb1) =>
    match r2 with
    | .mk (put_first := ha2) (put_second := hb2) =>
      obtain ⟨rfl, rfl, rfl⟩ := QueuePutRun.det ha1 ha2
      obtain ⟨rfl, rfl, rfl⟩ := QueuePutRun.det hb1 hb2
      exact ⟨rfl, rfl, rfl⟩

private theorem slot_det {M P : Type} {refM : core.convert.AsRef M (Slice Meta)}
    {q : Queue M P} {sl1 sl2 : Usize} {w1 w2 : Nat}
    (r1 : QueuePushSlot refM q sl1 w1) (r2 : QueuePushSlot refM q sl2 w2) :
    sl1 = sl2 ∧ w1 = w2 := by
  match r1 with
  | .mk (meta_ref := hm1) (add_idx := ha1) (wrap_run := hw1) =>
    match r2 with
    | .mk (meta_ref := hm2) (add_idx := ha2) (wrap_run := hw2) =>
      rw [hm1, Result.ok.injEq] at hm2; subst hm2
      rw [ha1, Result.ok.injEq] at ha2; subst ha2
      exact WrapSlotRun.det hw1 hw2

private theorem meta_det {M P : Type} {mutM : core.convert.AsMut M (Slice Meta)}
    {q : Queue M P} {slot at_ len l1 l2 : Usize} {m : Meta} {m1 m2 : M}
    (r1 : QueuePushMeta mutM q slot at_ len m m1 l1)
    (r2 : QueuePushMeta mutM q slot at_ len m m2 l2) : m1 = m2 ∧ l1 = l2 := by
  match r1 with
  | .mk (meta_mut := hm1) (update := hu1) (inc_len := hi1) (meta_eq := hme1) =>
    match r2 with
    | .mk (meta_mut := hm2) (update := hu2) (inc_len := hi2) (meta_eq := hme2) =>
      rw [hm1, Result.ok.injEq, Prod.mk.injEq] at hm2
      obtain ⟨rfl, rfl⟩ := hm2
      rw [hu1, Result.ok.injEq] at hu2; subst hu2
      rw [hi1, Result.ok.injEq] at hi2; subst hi2
      exact ⟨hme1.trans hme2.symm, rfl⟩

private theorem commit_det {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {q q1 q2 : Queue M P} {at_ len next1 : Usize} {m : Meta} {w1 w2 : Nat}
    (r1 : QueuePushCommit refM mutM q at_ len next1 m q1 w1)
    (r2 : QueuePushCommit refM mutM q at_ len next1 m q2 w2) : q1 = q2 ∧ w1 = w2 := by
  match r1 with
  | .mk (slot_run := hs1) (meta_run := hm1) =>
    match r2 with
    | .mk (slot_run := hs2) (meta_run := hm2) =>
      obtain ⟨rfl, rfl⟩ := slot_det hs1 hs2
      obtain ⟨rfl, rfl⟩ := meta_det hm1 hm2
      exact ⟨rfl, rfl⟩

/-- Every run of `Queue::push_parts` produces the same flag, queue, and step count. -/
theorem QueuePushPartsRun.det {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q1 q2 : Queue M P} {m : Meta} {first second : Slice U8}
    {b1 b2 : Bool} {s1 s2 : Nat}
    (r1 : QueuePushPartsRun refM mutM refP mutP q m first second b1 q1 s1)
    (r2 : QueuePushPartsRun refM mutM refP mutP q m first second b2 q2 s2) :
    b1 = b2 ∧ q1 = q2 ∧ s1 = s2 := by
  match r1 with
  | .total_none (pay_ref := hp1) (total_run := ht1) =>
    match r2 with
    | .total_none (pay_ref := hp2) (total_run := ht2) =>
      rw [hp1, Result.ok.injEq] at hp2; subst hp2
      obtain ⟨_, rfl⟩ := TotalRun.det ht1 ht2
      exact ⟨rfl, rfl, rfl⟩
    | .place_none (pay_ref := hp2) (total_run := ht2) .. =>
      rw [hp1, Result.ok.injEq] at hp2; subst hp2
      obtain ⟨heq, _⟩ := TotalRun.det ht1 ht2; cases heq
    | .pushed (placement := hpl2) .. =>
      match hpl2 with
      | .mk (pay_ref := hp2) (total_run := ht2) .. =>
        rw [hp1, Result.ok.injEq] at hp2; subst hp2
        obtain ⟨heq, _⟩ := TotalRun.det ht1 ht2; cases heq
  | .place_none (pay_ref := hp1) (total_run := ht1) (place_run := hpl1) =>
    match r2 with
    | .total_none (pay_ref := hp2) (total_run := ht2) =>
      rw [hp1, Result.ok.injEq] at hp2; subst hp2
      obtain ⟨heq, _⟩ := TotalRun.det ht1 ht2; cases heq
    | .place_none (pay_ref := hp2) (total_run := ht2) (place_run := hpl2) =>
      rw [hp1, Result.ok.injEq] at hp2; subst hp2
      obtain ⟨hl, rfl⟩ := TotalRun.det ht1 ht2; cases hl
      obtain ⟨_, rfl⟩ := QueuePlaceRun.det hpl1 hpl2
      exact ⟨rfl, rfl, rfl⟩
    | .pushed (placement := hpl2) .. =>
      match hpl2 with
      | .mk (pay_ref := hp2) (total_run := ht2) (place_run := hp2') =>
        rw [hp1, Result.ok.injEq] at hp2; subst hp2
        obtain ⟨hl, _⟩ := TotalRun.det ht1 ht2; cases hl
        obtain ⟨heq, _⟩ := QueuePlaceRun.det hpl1 hp2'; cases heq
  | .pushed (placement := hpl1) (writes := hw1) (commit := hc1) =>
    match r2 with
    | .total_none (pay_ref := hp2) (total_run := ht2) =>
      match hpl1 with
      | .mk (pay_ref := hp1) (total_run := ht1) .. =>
        rw [hp1, Result.ok.injEq] at hp2; subst hp2
        obtain ⟨heq, _⟩ := TotalRun.det ht1 ht2; cases heq
    | .place_none (pay_ref := hp2) (total_run := ht2) (place_run := hpl2) =>
      match hpl1 with
      | .mk (pay_ref := hp1) (total_run := ht1) (place_run := hp1') =>
        rw [hp1, Result.ok.injEq] at hp2; subst hp2
        obtain ⟨hl, _⟩ := TotalRun.det ht1 ht2; cases hl
        obtain ⟨heq, _⟩ := QueuePlaceRun.det hp1' hpl2; cases heq
    | .pushed (placement := hpl2) (writes := hw2) (commit := hc2) =>
      obtain ⟨rfl, rfl, rfl⟩ := placement_det hpl1 hpl2
      obtain ⟨rfl, rfl, rfl⟩ := writes_det hw1 hw2
      obtain ⟨rfl, rfl⟩ := commit_det hc1 hc2
      exact ⟨rfl, rfl, rfl⟩

/-- Exact step count of `Queue::push_parts` on `q`, `first`, and `second`. -/
noncomputable def queuePushPartsSteps {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (q : Queue M P) (first second : Slice U8) : Nat :=
  open Classical in
  if hp : ∃ s_pay, refP.as_ref q.payload = ok s_pay then
    if ht : ∃ o_tot,
        fictionet_layer_udp.total (Slice.len hp.choose) (Slice.len first) (Slice.len second) =
          ok o_tot then
      match ht.choose with
      | none => 1 + 1
      | some len =>
        if hpl : ∃ o_place, Queue.place refM mutM refP mutP q len = ok o_place then
          match hpl.choose with
          | none => 1 + 1 + 1
          | some _ => 1 + (1 + 1) + (queuePutSteps first + queuePutSteps second) + 1
        else 1 + 1
    else 1
  else 1

theorem queue_push_parts_to_run {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q' : Queue M P} {m : Meta} {first second : Slice U8} {ok_flag : Bool}
    (h : Queue.push_parts refM mutM refP mutP q m first second = ok (ok_flag, q')) :
    QueuePushPartsRun refM mutM refP mutP q m first second ok_flag q'
      (queuePushPartsSteps refM mutM refP mutP q first second) := by
  unfold Queue.push_parts at h
  obtain ⟨s_pay, hpay, h1⟩ := Library.bind_ok_inv h
  have hexp : ∃ v, refP.as_ref q.payload = ok v := ⟨s_pay, hpay⟩
  have hchp : hexp.choose = s_pay := Result.ok.injEq.mp (hexp.choose_spec.symm.trans hpay)
  obtain ⟨o_tot, htot, h2⟩ := Library.bind_ok_inv h1
  have hrtot := total_to_run htot
  have hext : ∃ v,
      fictionet_layer_udp.total (Slice.len hexp.choose) (Slice.len first) (Slice.len second) =
        ok v := ⟨o_tot, hchp.symm ▸ htot⟩
  have hcht : hext.choose = o_tot :=
    Result.ok.injEq.mp (hext.choose_spec.symm.trans (by rw [hchp]; exact htot))
  cases o_tot with
  | none =>
    simp only [Result.ok.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hst : queuePushPartsSteps refM mutM refP mutP q first second = 1 + 1 := by
      unfold queuePushPartsSteps
      simp only [hexp, ↓reduceDIte, hext, hcht]
    rw [hst]
    exact .total_none hpay hrtot
  | some len =>
    obtain ⟨o_place, hplace, h3⟩ := Library.bind_ok_inv h2
    have hrplace := queue_place_to_run hplace
    have hexpl : ∃ v, Queue.place refM mutM refP mutP q len = ok v := ⟨o_place, hplace⟩
    have hchpl : hexpl.choose = o_place := Result.ok.injEq.mp (hexpl.choose_spec.symm.trans hplace)
    cases o_place with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      have hst : queuePushPartsSteps refM mutM refP mutP q first second = 1 + 1 + 1 := by
        unfold queuePushPartsSteps
        simp only [hexp, ↓reduceDIte, hext, hcht, hexpl, hchpl]
      rw [hst]
      exact .place_none hpay hrtot hrplace
    | some at_ =>
      obtain ⟨⟨next, q1⟩, hput1, h4⟩ := Library.bind_ok_inv h3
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
      have hst : queuePushPartsSteps refM mutM refP mutP q first second =
          1 + (1 + 1) + (queuePutSteps first + queuePutSteps second) + 1 := by
        unfold queuePushPartsSteps
        simp only [hexp, ↓reduceDIte, hext, hcht, hexpl, hchpl]
      rw [hst]
      exact .pushed (.mk hpay hrtot hrplace) (.mk hrput1 hrput2)
        (.mk (.mk hmeta hidx hrwrap) (.mk hmut hupd hinc))

private theorem writes_eval {M P : Type}
    {refM : core.convert.AsRef M (Slice Meta)}
    {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)}
    {mutP : core.convert.AsMut P (Slice U8)}
    {q q2 : Queue M P} {at_ next1 : Usize} {first second : Slice U8} {w : Nat} {α : Type}
    {f : Usize → Queue M P → Result α}
    (h : QueuePushWrites mutP q at_ first second next1 q2 w) :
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
    {q : Queue M P} {slot : Usize} {w : Nat} {α : Type} {f : Usize → Result α}
    (h : QueuePushSlot refM q slot w) :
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
    {q q' : Queue M P} {at_ len next1 : Usize} {m : Meta} {w : Nat}
    (h : QueuePushCommit refM mutM q at_ len next1 m q' w) :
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
    {q : Queue M P} {first second : Slice U8} {len at_ : Usize} {w : Nat}
    {f : Usize → Usize → Result (Bool × Queue M P)}
    (h : QueuePushPlacement refM refP q first second len at_ w) :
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
    {q q' : Queue M P} {m : Meta} {first second : Slice U8} {ok_flag : Bool} {steps : Nat}
    (run : QueuePushPartsRun refM mutM refP mutP q m first second ok_flag q' steps) :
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
  | .pushed (placement := hpl) (writes := hw) (commit := hc) =>
    refine Eq.trans (placement_eval hpl) ?_
    dsimp only
    exact Eq.trans (writes_eval hw) (commit_eval hc)

/-- `Queue::push_parts` returns `(ok_flag, q')` if and only if a `QueuePushPartsRun` yields it. -/
theorem queue_push_parts_effect {M P : Type}
    (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8))
    (q q' : Queue M P) (m : Meta) (first second : Slice U8) (ok_flag : Bool) :
    Queue.push_parts refM mutM refP mutP q m first second = ok (ok_flag, q') ↔
      QueuePushPartsRun refM mutM refP mutP q m first second ok_flag q'
        (queuePushPartsSteps refM mutM refP mutP q first second) :=
  ⟨queue_push_parts_to_run, queue_push_parts_of_run⟩

end UdpEffect
