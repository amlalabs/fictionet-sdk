import Http2EngineSteps

/-! # The translated constructor starts in the spec's start state

`Http2::new` (engines/http2/src) against `Interface.Config.start`
(`Http2EngineSpec.lean`): for every configuration the constructor returns;
when it gives an engine, that engine is related to the spec's start state,
which meets the spec's memory bound; when it gives none, the spec refuses the
configuration too, or the budgets exceed the documented maxima the engine
allocates within (`MAX_RECORDS`, `MAX_OCTETS`). This is core's `Starts`
shape, with `Valid` the spec's acceptance and those maxima.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineTable Http2EngineSweep Http2EngineSteps
open Http2Spec Http2Spec.Interface

namespace Http2EngineStarts

/-! ## The allocation loops -/

theorem with_capacity_loop_spec {T : Type} (cap : Usize) :
    ∀ (n : Nat) (slots : alloc.vec.Vec (Option T)) (pos : Usize), cap.val - pos.val = n →
      pos.val ≤ cap.val → slots.val.length + (cap.val - pos.val) ≤ Usize.max →
      ∃ v, fictionet_engine_http2.ring.Ring.with_capacity_loop cap slots pos = ok v ∧
        v.val = slots.val ++ List.replicate (cap.val - pos.val) none := by
  intro n
  induction n with
  | zero =>
    intro slots pos hn hle hroom
    rw [fictionet_engine_http2.ring.Ring.with_capacity_loop]
    have hlt : ¬ pos < cap := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨slots, rfl, by simp [show cap.val - pos.val = 0 by omega]⟩
  | succ n ih =>
    intro slots pos hn hle hroom
    rw [fictionet_engine_http2.ring.Ring.with_capacity_loop]
    have hlt : pos < cap := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec slots none (by omega))
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by scalar_tac)
    replace hp1v : p1.val = pos.val + 1 := by rw [hp1v]; rfl
    simp only [hlt, ↓reduceIte, hs1, hp1, bind_ok]
    obtain ⟨v, hv, hvv⟩ := ih s1 p1 (by omega) (by omega) (by rw [hs1v]; simp; omega)
    refine ⟨v, hv, ?_⟩
    rw [hvv, hs1v, hp1v, List.append_assoc]
    congr 1
    rw [show cap.val - pos.val = (cap.val - (pos.val + 1)) + 1 by omega, List.replicate_succ]
    rfl

theorem ping_limit_eq : fictionet_engine_http2.PING_LIMIT = 8#usize := by
  unfold fictionet_engine_http2.PING_LIMIT; rfl

theorem new_loop0_spec :
    ∀ (n : Nat) (v : alloc.vec.Vec Usize), 8 - v.val.length = n → v.val.length ≤ 8 →
      ∃ w, fictionet_engine_http2.Http2.new_loop0 v = ok w ∧
        w.val = v.val ++ List.replicate (8 - v.val.length) 0#usize := by
  intro n
  induction n with
  | zero =>
    intro v hn hle
    rw [fictionet_engine_http2.Http2.new_loop0]
    have hlt : ¬ alloc.vec.Vec.len v < fictionet_engine_http2.PING_LIMIT := by
      rw [ping_limit_eq]; intro h; have := (UScalar.lt_equiv _ _).mp h; simp at this; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨v, rfl, by simp [show 8 - v.val.length = 0 by omega]⟩
  | succ n ih =>
    intro v hn hle
    rw [fictionet_engine_http2.Http2.new_loop0]
    have hlt : alloc.vec.Vec.len v < fictionet_engine_http2.PING_LIMIT := by
      rw [ping_limit_eq]; apply (UScalar.lt_equiv _ _).mpr; simp; omega
    obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec v 0#usize (by scalar_tac))
    simp only [hlt, ↓reduceIte, hv1, bind_ok]
    obtain ⟨w, hw, hwv⟩ := ih v1 (by rw [hv1v]; simp; omega) (by rw [hv1v]; simp; omega)
    refine ⟨w, hw, ?_⟩
    rw [hwv, hv1v, List.append_assoc]
    congr 1
    simp only [List.length_append, List.length_singleton]
    rw [show 8 - v.val.length = (8 - (v.val.length + 1)) + 1 by omega, List.replicate_succ]
    rfl

theorem new_loop1_spec (i : Usize) (h8 : 8 * i.val ≤ UScalar.max UScalarTy.Usize) :
    ∀ (n : Nat) (v : alloc.vec.Vec U32) (pos : Usize), 8 * i.val - pos.val = n →
      pos.val ≤ 8 * i.val → v.val.length + (8 * i.val - pos.val) ≤ Usize.max →
      ∃ w, fictionet_engine_http2.Http2.new_loop1 i v pos = ok w ∧
        w.val = v.val ++ List.replicate (8 * i.val - pos.val) 0#u32 := by
  have hm : ∃ m : Usize, fictionet_engine_http2.PING_LIMIT * i = ok m ∧ m.val = 8 * i.val := by
    rw [ping_limit_eq]
    obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.mul_spec (x := 8#usize) (y := i) h8)
    exact ⟨m, hm, by rw [hmv]; rfl⟩
  obtain ⟨m, hmul, hmv⟩ := hm
  intro n
  induction n with
  | zero =>
    intro v pos hn hle hroom
    rw [fictionet_engine_http2.Http2.new_loop1]
    have hlt : ¬ pos < m := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hmul, bind_ok, hlt, ↓reduceIte]
    exact ⟨v, rfl, by simp [show 8 * i.val - pos.val = 0 by omega]⟩
  | succ n ih =>
    intro v pos hn hle hroom
    rw [fictionet_engine_http2.Http2.new_loop1]
    have hlt : pos < m := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec v 0#u32 (by omega))
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by scalar_tac)
    replace hp1v : p1.val = pos.val + 1 := by rw [hp1v]; rfl
    simp only [hmul, bind_ok, hlt, ↓reduceIte, hv1, hp1]
    obtain ⟨w, hw, hwv⟩ := ih v1 p1 (by omega) (by omega) (by rw [hv1v]; simp; omega)
    refine ⟨w, hw, ?_⟩
    rw [hwv, hv1v, hp1v, List.append_assoc]
    congr 1
    rw [show 8 * i.val - pos.val = (8 * i.val - (pos.val + 1)) + 1 by omega, List.replicate_succ]
    rfl

/-- The record the table's storage is filled with. -/
abbrev blank : Row := { id := 0#u32, stream := {
  send_window := fictionet_engine_http2.streams.INITIAL_WINDOW,
  recv_window := fictionet_engine_http2.streams.INITIAL_WINDOW, received := 0#u64, delivered := 0#u64,
  owed := 0#u64, sent_content := 0#u64, closed_at := 0#u64, declared := none,
  send_declared := none, reset_at := none, state := .Idle, send_phase := .Initial,
  recv_phase := .Initial, send_awaits_positive := false, requested := false,
  responded := false, failed := false, end_delivered := false, closed_delivered := false,
  racing := false, passed := false, connect_requested := false, head_requested := false,
  tunnel := false, no_content := false, send_no_content := false, connect_ready := false,
  peer_saw := false } }

theorem rows_loop_spec (cap : Usize) :
    ∀ (n : Nat) (rows : alloc.vec.Vec Row) (pos : Usize), cap.val - pos.val = n →
      pos.val ≤ cap.val → rows.val.length + (cap.val - pos.val) ≤ Usize.max →
      ∃ v, fictionet_engine_http2.streams.Streams.with_capacity_loop cap rows pos = ok v ∧
        v.val = rows.val ++ List.replicate (cap.val - pos.val) blank := by
  intro n
  induction n with
  | zero =>
    intro rows pos hn hle hroom
    rw [fictionet_engine_http2.streams.Streams.with_capacity_loop]
    have hlt : ¬ pos < cap := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨rows, rfl, by simp [show cap.val - pos.val = 0 by omega]⟩
  | succ n ih =>
    intro rows pos hn hle hroom
    rw [fictionet_engine_http2.streams.Streams.with_capacity_loop]
    have hlt : pos < cap := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec rows blank (by omega))
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by scalar_tac)
    replace hp1v : p1.val = pos.val + 1 := by rw [hp1v]; rfl
    simp only [hlt, ↓reduceIte, fictionet_engine_http2.streams.Stream.new, bind_ok, hr1, hp1]
    obtain ⟨v, hv, hvv⟩ := ih r1 p1 (by omega) (by omega) (by rw [hr1v]; simp; omega)
    refine ⟨v, hv, ?_⟩
    rw [hvv, hr1v, hp1v, List.append_assoc]
    congr 1
    rw [show cap.val - pos.val = (cap.val - (pos.val + 1)) + 1 by omega, List.replicate_succ]
    rfl

end Http2EngineStarts
