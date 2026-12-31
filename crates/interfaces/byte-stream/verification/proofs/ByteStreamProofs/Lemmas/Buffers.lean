module

public import FictionetInterfaceByteStream
public import OctetsProofs
public import Queue
public import ByteStream.Ownership
import all FictionetCore.Groups.queue_Queue_is_empty
import all FictionetCore.Groups.queue_Queue_pop
import all FictionetInterfaceByteStream.Groups.buffers_Buffers
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_front
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_impl_charged
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_is_empty
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_len
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_new
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_pop
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_push
import all FictionetInterfaceByteStream.Groups.buffers_Buffers_room

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open TableProofs (ok_of_spec)
open byte_stream.octets (Octets)
open fictionet_interface_byte_stream.buffers (Buffers)

namespace BuffersProofs

open ByteStream

set_option autoImplicit false

variable {B : Type} {N : Usize}

def limits (b : Buffers B N) : Ownership.Limits :=
  ⟨N.val, b.capacity.val, b.segment.val, b.backing.val⟩

def footprint (view : B → Slice U8) (s : Octets B) : Ownership.Footprint :=
  ⟨(OctetsProofs.length s).val, OctetsProofs.backing view s⟩

/-- The actual owned values remain in FIFO order. Only their storage
counts are abstracted by Ownership; it does not replace payload contents. -/
structure Represents (view : B → Slice U8) (b : Buffers B N) (xs : List (Octets B)) : Prop where
  queue : QueueProofs.Holds b.queue xs
  valid : (limits b).Valid
  charged : b.charged.val = Ownership.visible (xs.map (footprint view))
  fits : Ownership.Fits (limits b) (xs.map (footprint view))

theorem new_spec (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (capacity segment backing : Usize) :
    ∃ result, Buffers.new N inst capacity segment backing = ok result ∧
      match result with
      | none => ¬ (Ownership.Limits.mk N.val capacity.val segment.val backing.val).Valid
      | some b => Represents view b [] ∧ b.capacity = capacity ∧
          b.segment = segment ∧ b.backing = backing := by
  unfold Buffers.new
  split
  · rename_i invalid
    refine ⟨none, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at invalid
    simp only [Ownership.Limits.Valid]
    rcases invalid with (zero | zero) | large
    · subst zero; simp
    · subst zero; simp
    · have := (UScalar.lt_equiv _ _).mp large; omega
  · rename_i valid
    obtain ⟨q, hq, hr⟩ := QueueProofs.new_spec (Octets B) N
    simp only [hq, bind_ok]
    refine ⟨_, rfl, ⟨hr, ?_, rfl, Ownership.empty_fits _⟩, rfl, rfl, rfl⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at valid
    simp only [limits, Ownership.Limits.Valid]
    rcases valid with ⟨⟨hn, hs⟩, hcap⟩
    have := N.hmax
    scalar_tac

theorem len_spec (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {b : Buffers B N} {xs : List (Octets B)} (h : Represents view b xs) :
    ∃ n, Buffers.len inst b = ok n ∧ n.val = xs.length := by
  exact QueueProofs.len_spec b.queue xs h.queue

theorem is_empty_spec (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {b : Buffers B N} {xs : List (Octets B)} (h : Represents view b xs) :
    Buffers.is_empty inst b = ok (decide (xs = [])) :=
  QueueProofs.is_empty_spec b.queue xs h.queue

theorem charged_spec (inst : core.convert.AsRef B (Slice U8))
    {view : B → Slice U8} {b : Buffers B N} {xs : List (Octets B)}
    (h : Represents view b xs) :
    ∃ n, Buffers.impl.charged inst b = ok n ∧ n.val = Ownership.visible (xs.map (footprint view)) :=
  ⟨b.charged, rfl, h.charged⟩

theorem room_spec (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {b : Buffers B N} {xs : List (Octets B)} (h : Represents view b xs) :
    ∃ r, Buffers.room inst b = ok r ∧
      (r = true ↔ Ownership.room (limits b) (xs.map (footprint view))) := by
  have hc : b.segment.val ≤ b.capacity.val := h.valid.2.2
  obtain ⟨n, hn, hv⟩ := QueueProofs.len_spec b.queue xs h.queue
  obtain ⟨space, hs, hsv⟩ := ok_of_spec (Usize.sub_spec (x := b.capacity) (y := b.segment) hc)
  simp only [Buffers.room, hn, hs, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Ownership.room, limits, List.length_map]
  have hnlt := UScalar.lt_equiv n N
  have hcle := UScalar.le_equiv b.charged space
  rw [hnlt, hcle, hv, h.charged, hsv.1]
  omega

theorem pop_empty (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {b : Buffers B N} (h : Represents view b []) :
    Buffers.pop inst b = ok (none, b) := by
  have length := h.queue.1
  have zero : b.queue.len = 0#usize := by scalar_tac
  simp [Buffers.pop, queue.Queue.pop, zero]

theorem pop_spec (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {b : Buffers B N} {xs : List (Octets B)} (h : Represents view b xs) :
    ∃ b', Buffers.pop inst b = ok (xs.head?, b') ∧
      Represents view b' xs.tail ∧ limits b' = limits b := by
  obtain ⟨q, hq, qr⟩ := QueueProofs.pop_spec b.queue xs h.queue
  simp only [Buffers.pop, hq, bind_ok]
  cases xs with
  | nil =>
    exact ⟨_, rfl, ⟨qr, h.valid, h.charged, h.fits⟩, rfl⟩
  | cons s rest =>
    have sum : b.charged.val = (OctetsProofs.length s).val +
        Ownership.visible (rest.map (footprint view)) := by
      simpa [Ownership.visible, footprint] using h.charged
    obtain ⟨remaining, hr, hrv⟩ := ok_of_spec
      (Usize.sub_spec (x := b.charged) (y := OctetsProofs.length s) (by omega))
    refine ⟨{ b with queue := q, charged := remaining }, ?_, ⟨qr, h.valid, ?_, ?_⟩, rfl⟩
    · simp [OctetsProofs.len_spec, hr]
    · simp only [List.tail_cons]; omega
    · exact Ownership.tail_fits h.fits

/-- A queue that gives a range is not empty. -/
theorem is_empty_of_pop (inst : core.convert.AsRef B (Slice U8)) {b b' : Buffers B N}
    {s : Octets B} (h : Buffers.pop inst b = ok (some s, b')) :
    Buffers.is_empty inst b = ok false := by
  by_cases zero : b.queue.len = 0#usize
  · simp [Buffers.pop, queue.Queue.pop, zero] at h
  · simp [Buffers.is_empty, queue.Queue.is_empty, zero]

/-- `front` shows the range `pop` takes, where it sits. -/
theorem front_spec (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {b : Buffers B N} {xs : List (Octets B)} (h : Represents view b xs) :
    Buffers.front inst b = ok xs.head? := by
  obtain ⟨_, shown, _, _, _⟩ := QueueProofs.front_discard_spec b.queue xs h.queue
  simp [Buffers.front, shown]

theorem push_spec (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {b : Buffers B N} {xs : List (Octets B)} (h : Represents view b xs) (s : Octets B) :
    ∃ r b', Buffers.push inst b s = ok (r, b') ∧ limits b' = limits b ∧
      match r with
      | .Ok _ => Represents view b' (xs ++ [s]) ∧
          Ownership.offer (limits b) (xs.map (footprint view)) (footprint view s) =
            some ((xs ++ [s]).map (footprint view))
      | .Err returned => returned = s ∧ b' = b ∧
          Ownership.offer (limits b) (xs.map (footprint view)) (footprint view s) = none := by
  have budget : b.charged.val ≤ b.capacity.val := by
    rw [h.charged]
    exact h.fits.2.1
  obtain ⟨backing, hb, hbval⟩ := OctetsProofs.backing_len_spec inst view law s
  obtain ⟨space, hs, hsv⟩ := ok_of_spec
    (Usize.sub_spec (x := b.capacity) (y := b.charged) budget)
  have zero : (0#usize).val = 0 := rfl
  simp only [Buffers.push, OctetsProofs.len_spec, hb, hs, bind_ok]
  split
  · rename_i invalid
    refine ⟨_, b, rfl, rfl, rfl, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.eq_equiv, UScalar.lt_equiv] at invalid
    have notFits : ¬ ((footprint view s).Fits (limits b) ∧ xs.length < N.val ∧
        Ownership.visible (xs.map (footprint view)) + (footprint view s).size ≤ b.capacity.val) := by
      simp only [Ownership.Footprint.Fits, footprint, limits]
      rw [← h.charged, ← hbval]
      have := hsv.1
      omega
    simp only [Ownership.offer, List.length_map]
    split
    · rename_i condition
      exact False.elim (notFits condition)
    · rfl
  · rename_i valid
    have allowed : (footprint view s).Fits (limits b) ∧
        Ownership.visible (xs.map (footprint view)) + (footprint view s).size ≤ b.capacity.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, UScalar.eq_equiv, UScalar.lt_equiv] at valid
      simp only [Ownership.Footprint.Fits, footprint, limits]
      rw [← h.charged, ← hbval]
      have := hsv.1
      omega
    obtain ⟨r, q, hq, result⟩ := QueueProofs.push_spec b.queue xs h.queue s
    simp only [hq, bind_ok]
    rcases result with ⟨slot, rfl, queue⟩ | ⟨full, rfl, rfl⟩
    · have offered : Ownership.offer (limits b) (xs.map (footprint view)) (footprint view s) =
          some ((xs ++ [s]).map (footprint view)) := by
        have admitted : (footprint view s).Fits (limits b) ∧
            (xs.map (footprint view)).length < (limits b).slots ∧
            Ownership.visible (xs.map (footprint view)) + (footprint view s).size ≤
              (limits b).bytes := ⟨allowed.1, by simpa [limits] using slot, allowed.2⟩
        unfold Ownership.offer
        split
        · simp
        · contradiction
      have within : b.charged.val + (OctetsProofs.length s).val ≤ Usize.max := by
        have cap : b.capacity.val ≤ Usize.max := by scalar_tac
        have amount := allowed.2
        simp only [footprint] at amount
        rw [← h.charged] at amount
        omega
      obtain ⟨charged, hc, hcv⟩ := ok_of_spec
        (Usize.add_spec (x := b.charged) (y := OctetsProofs.length s) within)
      refine ⟨.Ok (), { b with queue := q, charged := charged }, ?_, rfl,
        ⟨queue, h.valid, ?_, Ownership.offer_fits h.fits offered⟩, offered⟩
      · simp [hc]
      · simp [hcv, h.charged, Ownership.visible, List.sum_append, footprint]
    · refine ⟨.Err s, b, ?_, rfl, rfl, rfl, ?_⟩
      · rfl
      · have noSlot : ¬ xs.length < N.val := by omega
        simp [Ownership.offer, limits, noSlot]

/-- Reachability uses the translated operations themselves. It places no
size restriction on offers; oversized ranges must be returned intact. -/
inductive Reachable (inst : core.convert.AsRef B (Slice U8)) : Buffers B N → Prop
  | created {capacity segment backing b} :
      Buffers.new N inst capacity segment backing = ok (some b) → Reachable inst b
  | pushed {b b' s r} : Reachable inst b → Buffers.push inst b s = ok (r, b') → Reachable inst b'
  | popped {b b' s} : Reachable inst b → Buffers.pop inst b = ok (s, b') → Reachable inst b'

theorem Reachable.represents (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) {b : Buffers B N} (reach : Reachable inst b) :
    ∃ xs, Represents view b xs := by
  induction reach with
  | @created capacity segment backing b created =>
    obtain ⟨result, hr, spec⟩ := new_spec inst view capacity segment backing
    rw [created] at hr
    simp only [ok.injEq] at hr
    cases hr
    exact ⟨[], spec.1⟩
  | @pushed b b' s r _ pushed ih =>
    obtain ⟨xs, hxs⟩ := ih
    obtain ⟨r', q, hp, _, result⟩ := push_spec inst view law hxs s
    rw [pushed] at hp
    simp only [ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases r with
    | Ok _ => exact ⟨xs ++ [s], result.1⟩
    | Err _ => exact ⟨xs, by rw [result.2.1]; exact hxs⟩
  | @popped b b' s _ popped ih =>
    obtain ⟨xs, hxs⟩ := ih
    obtain ⟨q, hp, hq, _⟩ := pop_spec inst hxs
    rw [popped] at hp
    simp only [ok.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨xs.tail, hq⟩

/-- Bounds all values retained by the translated queue, including buffers
pinned by small ranges. Allocation overhead remains the buffer provider's
explicit contract; AsRef cannot measure hidden allocations. -/
theorem reachable_memory (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) {b : Buffers B N} (reach : Reachable inst b) :
    ∃ xs, QueueProofs.Holds b.queue xs ∧ xs.length ≤ N.val ∧
      b.charged.val = Ownership.visible (xs.map (footprint view)) ∧
      b.charged.val ≤ b.capacity.val ∧
      Ownership.pinned (xs.map (footprint view)) ≤ N.val * b.backing.val := by
  obtain ⟨xs, h⟩ := reach.represents inst view law
  have bounded := Ownership.memory h.fits
  exact ⟨xs, h.queue, h.queue.2.1, h.charged, by rw [h.charged]; exact bounded.2.1, bounded.2.2⟩

theorem room_accepts (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view) {b : Buffers B N} {xs : List (Octets B)}
    (h : Represents view b xs) (s : Octets B)
    (room : Buffers.room inst b = ok true) (fits : (footprint view s).Fits (limits b)) :
    ∃ b', Buffers.push inst b s = ok (.Ok (), b') ∧ Represents view b' (xs ++ [s]) := by
  obtain ⟨r, hr, hroom⟩ := room_spec inst h
  rw [room] at hr
  simp only [ok.injEq] at hr
  cases hr
  have offered := Ownership.room_accepts (hroom.mp rfl) fits
  obtain ⟨result, b', hp, _, hs⟩ := push_spec inst view law h s
  cases result with
  | Ok value => cases value; exact ⟨b', hp, hs.1⟩
  | Err _ => rw [hs.2.2] at offered; contradiction

inductive Pulls (inst : core.convert.AsRef B (Slice U8)) :
    Buffers B N → List (Octets B) → Buffers B N → Prop
  | nil {b} : Pulls inst b [] b
  | cons {b b' final s rest} : Buffers.pop inst b = ok (some s, b') →
      Pulls inst b' rest final → Pulls inst b (s :: rest) final

/-- A finite drain returns exactly the original owned values, in order,
and restores room. This is an actual translated-pop execution. -/
theorem drain_room (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {b : Buffers B N} {xs : List (Octets B)} (h : Represents view b xs) :
    ∃ final, Pulls inst b xs final ∧ Represents view final [] ∧ Buffers.room inst final = ok true := by
  induction xs generalizing b with
  | nil =>
    obtain ⟨r, hr, hroom⟩ := room_spec inst h
    have yes : r = true := hroom.mpr (Ownership.empty_room h.valid)
    exact ⟨b, .nil, h, yes ▸ hr⟩
  | cons s rest ih =>
    obtain ⟨b', hp, hrep, _⟩ := pop_spec inst h
    obtain ⟨final, pulls, rep, room⟩ := ih hrep
    exact ⟨final, .cons hp pulls, rep, room⟩

#print axioms new_spec
#print axioms room_spec
#print axioms pop_spec
#print axioms push_spec
#print axioms reachable_memory
#print axioms room_accepts
#print axioms drain_room

end BuffersProofs
