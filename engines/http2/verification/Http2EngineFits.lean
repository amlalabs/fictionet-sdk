import Http2EngineFail

/-! # The engine's budget test reads the spec's quantities

`Http2::fits` (engines/http2/src) tests the spec's `fits` budgets on kept
counts instead of scanning: the table's `count` for `stored`, the fragment
buffer's `frames` and `len` for the open field block's frames and octets,
and `content_bytes` for the content `receiveReservation` charges. This file
proves each kept count equal to the spec's quantity under `Represents`.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineTable Http2EngineSweep Http2EngineSteps
  Http2EngineStarts Http2EngineDrains Http2EngineFail
open Http2Spec Http2Spec.Interface

namespace Http2EngineFits

variable {B : Type}

theorem order_length (t : Table) (hs : Slots t) : (order t).length = t.count.val := by
  have := hs.counted
  simp only [order, List.length_take]
  omega

/-- Every stored identifier is at most the higher of the two high-water marks. -/
theorem stored_below (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∀ s ∈ order x.streams, idOf x.streams s ≤ max a.engine.localHigh a.engine.remoteHigh := by
  intro s member
  have named := (h.named s member).2
  rw [h.localHigh, h.remoteHigh]
  split at named <;> omega

/-- RFC 9113 section 5.1.1 (`stored`): the records the spec keeps are the
table's stored slots, so their number is the table's count. -/
theorem stored_eq (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) : stored a.engine = x.streams.count.val := by
  unfold stored
  have keys := keys_filter x.streams h.slots a.engine.streams h.records
    (fun st => st != ({} : Http2Spec.Stream)) (by simp) _ (stored_below bytes x a h)
  rw [keys, List.length_map, List.filter_eq_self.mpr, order_length x.streams h.slots]
  intro s member
  simpa using h.nondefault s member

/-- RFC 9113 sections 4.3 and 10.5.1: the fragment octets the spec charges
to the block budget are the fragment buffer's length. -/
theorem fragment_octets_eq (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    a.fragments.bytes.length = x.fragments.len.val := by
  obtain ⟨same, room⟩ := h.fragments
  rw [same]
  simp only [fragmentsOf, List.length_map, List.length_take]
  omega

/-- `keys_filter` for content: the identifiers whose content meets `P`, in
the order `keys` lists them, are the stored slots whose held octets meet
it, ascending. -/
theorem keys_filter_content (t : Table) (A : Chunks) (hs : Slots t) (r : Records Bytes)
    (hr : ContentIs t A r) (P : Bytes → Bool) (hP : P [] = false) (high : Nat)
    (hhigh : ∀ s ∈ order t, idOf t s ≤ high) :
    (r.keys high).filter (fun k => P (r k)) =
      ((order t).filter (fun s => P ((octetsOf A (heldOf t s)).map octet))).map (idOf t) := by
  obtain ⟨⟨m, rfl, -⟩, hget⟩ := hr
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · have hk : m.keys.Pairwise (· < ·) :=
      m.ordered_keys.imp (fun h => Nat.compare_eq_lt.mp h)
    exact hk.sublist (List.filter_sublist.trans List.filter_sublist)
  · exact List.pairwise_map.mpr (hs.sorted.sublist List.filter_sublist)
  · intro k
    simp only [Records.keys, List.mem_filter, List.mem_map, Std.ExtTreeMap.mem_keys,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      rw [hget k] at hp
      cases hsl : slotOf t k with
      | none => rw [hsl] at hp; simp [hP] at hp
      | some s =>
        rw [hsl] at hp
        have hm := List.mem_of_find?_eq_some hsl
        have he := List.find?_some hsl
        simp only [decide_eq_true_eq] at he
        exact ⟨s, ⟨hm, by simpa using hp⟩, he⟩
    · rintro ⟨s, ⟨hm, hp⟩, rfl⟩
      have hget' := hget (idOf t s)
      rw [slotOf_eq t hs s hm] at hget'
      simp only [Option.map_some, Option.getD_some] at hget'
      refine ⟨⟨?_, hhigh s hm⟩, by rw [hget']; exact hp⟩
      by_contra hn
      have : Records.get (.finite m) (idOf t s) = default :=
        Std.ExtTreeMap.getD_eq_fallback hn
      rw [hget'] at this
      rw [this] at hp
      exact absurd hp (by rw [show (default : Bytes) = [] from rfl, hP]; simp)

/-- A sum loses nothing when its zero terms are left out. -/
theorem sum_filter_ne_zero {α : Type} (l : List α) (f : α → Nat) :
    ((l.filter (fun a => f a != 0)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    by_cases z : f a = 0
    · simp [z, ih]
    · simp [z, ih]

/-- The content the spec charges (`contentBytes`) is the engine's kept
`content_bytes`: every stored slot's held octets, and nothing else. -/
theorem content_bytes_eq (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) : contentBytes a = x.content_bytes.val := by
  unfold contentBytes
  rw [h.contentBytes, ← sum_filter_ne_zero (a.content.keys _)]
  have keys := keys_filter_content x.streams x.arena h.slots a.content h.content
    (fun bs => bs.length != 0) (by simp) _ (stored_below bytes x a h)
  have lengths : ∀ s ∈ order x.streams,
      (a.content (idOf x.streams s)).length = (heldOf x.streams s).len.val := by
    intro s member
    rw [h.content.2 (idOf x.streams s), slotOf_eq x.streams h.slots s member]
    simp only [Option.map_some, Option.getD_some, List.length_map]
    exact octetsOf_length x.arena _ h.arena _ (List.mem_map.mpr ⟨s, member, rfl⟩)
  change (((a.content.keys _).filter (fun k => (fun bs : Bytes => bs.length != 0)
    (a.content k))).map _).sum = _
  rw [keys, List.map_map, ← sum_filter_ne_zero (order x.streams)]
  have same : ∀ s ∈ order x.streams,
      ((fun bs : Bytes => bs.length != 0) ((octetsOf x.arena (heldOf x.streams s)).map octet)) =
        ((heldOf x.streams s).len.val != 0) := by
    intro s member
    simp only [List.length_map,
      octetsOf_length x.arena _ h.arena _ (List.mem_map.mpr ⟨s, member, rfl⟩)]
  rw [List.filter_congr same]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s member
  exact lengths s (List.mem_of_mem_filter member)

/-- Held content fits in its chunks. -/
theorem held_le (A : Chunks) (os : List Held) (h : ArenaHolds A os) (o : Held) (ho : o ∈ os) :
    o.len.val ≤ chunk * chunksOf o := by
  by_cases hz : o.len.val = 0
  · omega
  obtain ⟨hs, -⟩ := h.shape o ho (by omega)
  simp only [chunksOf, hz, ↓reduceIte, chunk] at hs ⊢
  omega

/-- The arena's content is at most its 2^23 chunks of 256 octets. -/
theorem held_sum_le (A : Chunks) (os : List Held) (h : ArenaHolds A os) :
    (os.map (fun o => o.len.val)).sum ≤ 2 ^ 31 := by
  have each : (os.map (fun o => o.len.val)).sum ≤ chunk * (os.map chunksOf).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro o ho
    exact held_le A os h o ho
  have chains : (os.map chunksOf).sum = (os.flatMap (chainOf A)).length := by
    rw [List.length_flatMap]
    congr 1
    exact List.map_congr_left (fun o _ => (chainOf_length A o).symm)
  have total := h.partition.length_eq
  simp only [List.length_append, List.length_range] at total
  have small := h.small
  simp only [chunk] at each
  omega

/-- The kept content count stays below 2^31, so `receive_reservation`
cannot overflow. -/
theorem content_bytes_le (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) : x.content_bytes.val ≤ 2 ^ 31 := by
  rw [h.contentBytes]
  have := held_sum_le x.arena _ h.arena
  simpa [List.map_map, Function.comp_def] using this

/-- `receiveReservation`: the content plus the window's positive part. -/
theorem receive_reservation_spec (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ r, fictionet_engine_http2.Http2.receive_reservation x = ok r ∧
      r.val = receiveReservation a := by
  have small := content_bytes_le bytes x a h
  unfold fictionet_engine_http2.Http2.receive_reservation receiveReservation
  rw [content_bytes_eq bytes x a h, h.recvWindow]
  have hb := x.recv_window.hBounds
  simp only [IScalarTy.numBits, Nat.reduceSub] at hb
  by_cases neg : x.recv_window < 0#i64
  · have hv : x.recv_window.val < 0 := by simpa [IScalar.lt_equiv] using neg
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.add_spec (x := x.content_bytes) (y := 0#u64)
      (by scalar_tac))
    refine ⟨r, by simp [neg, hr], ?_⟩
    have z : x.recv_window.val.toNat = 0 := Int.toNat_of_nonpos hv.le
    rw [hrv, z]
    simp
  · have hv : 0 ≤ x.recv_window.val := by
      simp only [IScalar.lt_equiv, not_lt] at neg
      simpa using neg
    have wval : (IScalar.hcast .U64 x.recv_window).val = x.recv_window.val.toNat := by
      rw [IScalar.hcast_val_eq]
      congr 1
      apply Int.emod_eq_of_lt hv
      simp only [UScalarTy.numBits]
      omega
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (U64.add_spec (x := x.content_bytes)
      (y := IScalar.hcast .U64 x.recv_window) (by rw [wval]; scalar_tac))
    refine ⟨r, by simp [neg, hr], ?_⟩
    rw [hrv, wval]

/-- `outputWork`: the three queues' lengths, far inside `usize`. -/
theorem output_work_spec (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ w, fictionet_engine_http2.Http2.output_work x = ok w ∧ w.val = outputWork a ∧
      w.val ≤ 3 * queueCapacity x := by
  obtain ⟨ws, wos, wfs, hws, -, -, haw, -⟩ := h.wire
  obtain ⟨es, os, fs, is, hes, -, -, -, hae, -⟩ := h.events
  obtain ⟨bs, hbs, hab⟩ := h.processFields
  have fw := hws.fits
  have fe := hes.fits
  have fb := hbs.fits
  rw [h.wireRoom] at fw
  rw [h.eventRoom] at fe
  rw [h.blockRoom] at fb
  have room := h.limitsRoom
  have hmax := usize_max_ge
  unfold queueCapacity at fw fe fb
  unfold fictionet_engine_http2.Http2.output_work
  obtain ⟨i, hi, hiv⟩ := usize_add x.wire.len x.events.len (by rw [hws.len, hes.len]; omega)
  obtain ⟨j, hj, hjv⟩ := usize_add i x.blocks.len (by rw [hiv, hws.len, hes.len, hbs.len]; omega)
  refine ⟨j, by simp [fictionet_engine_http2.ring.Ring.impl.len, hi, hj], ?_, ?_⟩
  · rw [hjv, hiv, hws.len, hes.len, hbs.len, outputWork, haw, Http2EngineWire.length_transmissionsOf, hae, hab, noticesOf_length]
    simp
  · rw [hjv, hiv, hws.len, hes.len, hbs.len]
    unfold queueCapacity
    omega

/-- `t` measures as the candidate `c`: the quantities `Interface.fits` reads. -/
structure Measures (t : Interface.State) (c : fictionet_engine_http2.Candidate) : Prop where
  work : outputWork t = c.work.val
  stored : stored t.engine = c.stored.val
  frames : t.fragments.frames = c.frames.val
  octets : t.fragments.bytes.length = c.fragment_octets.val
  queued : queuedBytes t = c.queued_bytes.val
  reservation : receiveReservation t = c.reservation.val

/-- `Http2::current` measures the state it is read on. -/
theorem current_spec (bytes : B → List UInt8) (x : Conn B) (a : Interface.State)
    (h : Represents bytes x a) :
    ∃ c, fictionet_engine_http2.Http2.current x = ok c ∧ Measures a c ∧
      c.work.val ≤ 3 * queueCapacity x := by
  obtain ⟨w, hw, hwv, hwr⟩ := output_work_spec bytes x a h
  obtain ⟨r, hr, hrv⟩ := receive_reservation_spec bytes x a h
  refine ⟨fictionet_engine_http2.Candidate.mk w x.streams.count x.fragments.frames
    x.fragments.len x.queued_bytes r,
    ?_, ⟨hwv.symm, stored_eq bytes x a h, ?_, fragment_octets_eq bytes x a h,
      h.queuedBytes.symm, hrv.symm⟩, hwr⟩
  · unfold fictionet_engine_http2.Http2.current
    simp [hw, hr, fictionet_engine_http2.streams.Streams.impl.count]
  · rw [h.fragments.1]; rfl

/-- RFC 9113 sections 4.3 and 10.5: `Http2::fits` on a candidate is the
spec's `fits` on any state that measures as the candidate. -/
theorem fits_spec (bytes : B → List UInt8) (x : Conn B) (a t : Interface.State)
    (h : Represents bytes x a) (c : fictionet_engine_http2.Candidate) (m : Measures t c) :
    fictionet_engine_http2.Http2.fits x c = ok (Interface.fits a t) := by
  unfold fictionet_engine_http2.Http2.fits Interface.fits descriptorsFit resourceFits
  rw [m.work, m.stored, m.frames, m.octets, m.queued, m.reservation, h.outputLimit,
    h.streamLimit, h.blockLimit, h.outputByteLimit, h.receiveLimit]
  simp only [lift, bind_ok, UScalar.le_equiv, cast_u64]

#print axioms stored_eq
#print axioms fragment_octets_eq
#print axioms content_bytes_eq
#print axioms content_bytes_le
#print axioms receive_reservation_spec
#print axioms output_work_spec
#print axioms current_spec
#print axioms fits_spec

end Http2EngineFits
