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

/-! ## The ring: an empty one, and appending -/

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem with_capacity_spec {T : Type} (cap : Usize) :
    ∃ r, fictionet_engine_http2.ring.Ring.with_capacity T cap = ok r ∧ RingHolds r [] ∧
      r.slots.val.length = cap.val := by
  obtain ⟨v, hv, hvv⟩ := with_capacity_loop_spec (T := T) cap cap.val
    (alloc.vec.Vec.with_capacity (Option T) cap) 0#usize (by simp) (by simp)
    (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)
  refine ⟨⟨v, 0#usize, 0#usize⟩, by simp [fictionet_engine_http2.ring.Ring.with_capacity, hv], ?_, ?_⟩
  · refine ⟨rfl, by simp, ?_, fun i hi => by simp at hi⟩
    by_cases hc : cap.val = 0
    · right; simp [hvv, hc, alloc.vec.Vec.with_capacity]
    · left; simp [hvv, alloc.vec.Vec.with_capacity]; omega
  · simp [hvv, alloc.vec.Vec.with_capacity]

theorem vec_len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp

theorem place_spec {T : Type} (r : Fifo T) (i : Usize) (hh : r.head.val < r.slots.val.length)
    (hi : i.val < r.slots.val.length) :
    ∃ p : Usize, fictionet_engine_http2.ring.Ring.place r i = ok p ∧
      p.val = (r.head.val + i.val) % r.slots.val.length := by
  unfold fictionet_engine_http2.ring.Ring.place
  obtain ⟨room, hroom, hroomv⟩ := usize_sub (alloc.vec.Vec.len r.slots) r.head
    (by rw [vec_len_val]; omega)
  rw [vec_len_val] at hroomv
  simp only [hroom, bind_ok]
  have hplace := ring_place r.slots.val.length r.head.val i.val hh hi
  have hmax := r.slots.property
  by_cases hlt : i.val < r.slots.val.length - r.head.val
  · have hc : i < room := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨s, hs, hsv⟩ := usize_add r.head i (by rw [UScalar.max_USize_eq]; omega)
    simp only [hlt, ↓reduceIte] at hplace
    exact ⟨s, by simp only [hc, ↓reduceIte, hs], by rw [hsv, ← hplace]⟩
  · have hc : ¬ i < room := by intro e; have := (UScalar.lt_equiv _ _).mp e; omega
    obtain ⟨s, hs, hsv⟩ := usize_sub i room (by omega)
    simp only [hlt, ↓reduceIte] at hplace
    exact ⟨s, by simp only [hc, ↓reduceIte, hs], by rw [hsv, ← hplace, hroomv]⟩

/-- Appending to a ring with room: the item goes after the others, the
storage keeps its size and the head stays. -/
theorem push_spec {T : Type} (r : Fifo T) (xs : List T) (y : T) (h : RingHolds r xs)
    (room : xs.length < r.slots.val.length) :
    ∃ r', fictionet_engine_http2.ring.Ring.push r y = ok (true, r') ∧ RingHolds r' (xs ++ [y]) ∧
      r'.slots.val.length = r.slots.val.length ∧ r'.head = r.head := by
  have hh : r.head.val < r.slots.val.length := by
    rcases h.head with hh | hh
    · exact hh
    · omega
  have hlen : r.len.val < r.slots.val.length := by rw [h.len]; exact room
  have hnf : ¬ r.len >= alloc.vec.Vec.len r.slots := by
    intro e; have := (UScalar.le_equiv _ _).mp e; rw [vec_len_val] at this; omega
  obtain ⟨p, hplace, hpv⟩ := place_spec r r.len hh hlen
  have hat : p.val < r.slots.val.length := by rw [hpv]; exact Nat.mod_lt _ (by omega)
  have hmax := r.slots.property
  obtain ⟨l, hl, hlv⟩ := usize_add r.len 1#usize (by rw [UScalar.max_USize_eq]; simp; omega)
  replace hlv : l.val = r.len.val + 1 := by rw [hlv]; rfl
  have hidx := Http2EngineTable.index_mut_ok r.slots p hat
  have hset : (alloc.vec.Vec.set r.slots p (some y)).val = r.slots.val.set p.val (some y) := by
    simp [alloc.vec.Vec.set_val_eq]
  refine ⟨{ r with slots := alloc.vec.Vec.set r.slots p (some y), len := l }, ?_, ?_, ?_, rfl⟩
  · unfold fictionet_engine_http2.ring.Ring.push
    simp only [hnf, ↓reduceIte, hplace, bind_ok]
    rw [hidx]
    simp [hl]
  · refine ⟨by simp [hlv, h.len], by simp [hset]; omega, by simp [hset]; exact Or.inl hh,
      fun i hi => ?_⟩
    simp only [hset, List.length_set]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlast : i = xs.length
    · subst hlast
      have hp : (r.head.val + xs.length) % r.slots.val.length = p.val := by rw [hpv, h.len]
      rw [hp, List.getElem?_set_self hat]
      simp
    · have hi' : i < xs.length := by omega
      rw [List.getElem?_set_ne]
      · rw [List.getElem_append_left hi']; exact h.items i hi'
      · intro e
        rw [hpv, h.len] at e
        by_cases hb : r.head.val + i < r.slots.val.length <;>
          by_cases hb' : r.head.val + xs.length < r.slots.val.length
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb'] at e; omega
        · rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_sub_mod (by omega),
            Nat.mod_eq_of_lt (by omega)] at e; omega
        · omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e; omega
  · simp [hset]

/-! ## The constructor's parts -/

theorem streams_with_capacity_spec (cap : Usize) :
    ∃ t, fictionet_engine_http2.streams.Streams.with_capacity cap = ok t ∧ TableHolds t ∅ := by
  obtain ⟨v, hv, -⟩ := rows_loop_spec cap cap.val (alloc.vec.Vec.with_capacity Row cap) 0#usize
    (by simp) (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)
  refine ⟨⟨v, 0#usize⟩, by simp [fictionet_engine_http2.streams.Streams.with_capacity, hv], ?_⟩
  refine ⟨by simp, by simp [Http2EngineView.stored], by simp [Http2EngineView.stored],
    fun k => by simp [Http2EngineView.stored]⟩

theorem settings_valid_spec (v : fictionet_engine_http2.Settings) :
    fictionet_engine_http2.Settings.valid v = ok ((settings v).Valid) := by
  have hw : fictionet_engine_http2.MAX_WINDOW = 2147483647#u32 := by
    unfold fictionet_engine_http2.MAX_WINDOW; rfl
  have h1 : v.header_table_size.val < 2 ^ 32 := by have := v.header_table_size.hBounds; scalar_tac
  have h2 : (v.max_concurrent_streams.map (·.val)).all (· < 2 ^ 32) = true := by
    cases v.max_concurrent_streams with
    | none => rfl
    | some n => have := n.hBounds; simp; scalar_tac
  have h3 : (v.max_header_list_size.map (·.val)).all (· < 2 ^ 32) = true := by
    cases v.max_header_list_size with
    | none => rfl
    | some n => have := n.hBounds; simp; scalar_tac
  have h1' : (settings v).headerTableSize < 2 ^ 32 := h1
  have h2' : (settings v).maxConcurrentStreams.all (· < 2 ^ 32) = true := h2
  have h3' : (settings v).maxHeaderListSize.all (· < 2 ^ 32) = true := h3
  unfold fictionet_engine_http2.Settings.valid
  rw [hw]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Settings.Valid, Bool.and_eq_true, decide_eq_true_eq, h1', h2', h3', and_true,
    UScalar.le_equiv]
  simp [settings, Http2.maxWindow, Http2.minMaxFrameSize, Http2.maxMaxFrameSize, MaxWindow,
    MaxFrame, and_assoc]

theorem u64_add (a b : U64) (h : a.val + b.val ≤ UScalar.max UScalarTy.U64) :
    ∃ c : U64, a + b = ok c ∧ c.val = a.val + b.val := by
  have := UScalar.add_spec (x := a) (y := b) h
  cases e : a + b <;> simp_all

theorem add3_spec (a b c d : U64) (n : Nat) (h : a.val + b.val + c.val + d.val ≤ 64)
    (e : a.val + b.val + c.val + d.val = n) :
    ∃ k : U64, (do let i ← a + b; let i1 ← i + c; i1 + d) = ok k ∧ k.val = n := by
  have hm : 64 ≤ UScalar.max UScalarTy.U64 := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := u64_add a b (by omega)
  obtain ⟨j, hj, hjv⟩ := u64_add i c (by omega)
  obtain ⟨k, hk, hkv⟩ := u64_add j d (by omega)
  exact ⟨k, by simp [hi, hj, hk], by omega⟩

theorem entry_count_spec (r : fictionet_engine_http2.Role) (v : fictionet_engine_http2.Settings) :
    ∃ k : U64, fictionet_engine_http2.entry_count r v = ok k ∧
      k.val = (Entries (role r) (settings v)).length := by
  unfold fictionet_engine_http2.entry_count
  cases r <;> cases hm : v.max_concurrent_streams <;> cases hl : v.max_header_list_size <;>
    simp only [fictionet_engine_http2.Role.server, bind_ok, Bool.false_eq_true, ↓reduceIte] <;>
    (apply add3_spec <;> simp [Entries, role, settings, hm, hl])

/-- A SETTINGS frame carries six octets per entry (RFC 9113 section 6.5.1). -/
theorem settings_payload_length (ack : Bool) (xs : List Http2.Setting) :
    (Http2.Frame.settings ack xs).payload.length = 6 * xs.length := by
  simp only [Http2.Frame.payload]
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.flatMap_cons, List.length_append, Http2.beBytes, List.length_map,
      Wire.length_beBytes, List.length_cons] at ih ⊢
    omega

theorem initial_spec :
    ∃ s, fictionet_engine_http2.Settings.initial = ok s ∧ settings s = {} :=
  ⟨_, rfl, by simp [settings, Http2.defaultHeaderTableSize, Http2.defaultWindow,
    Http2.minMaxFrameSize]⟩

theorem initial_window_val :
    fictionet_engine_http2.streams.INITIAL_WINDOW.val = InitialWindow := by
  unfold fictionet_engine_http2.streams.INITIAL_WINDOW; rfl

/-! ## The constructor -/

/-- The spec configuration a translated one stands for; the HPACK limits
belong to the field block decoder and are not the engine's. -/
def config (bytes : B → List UInt8) (hpack : Hpack.Limits) (c : fictionet_engine_http2.Config B) :
    Interface.Config where
  role := role c.role
  ours := settings c.ours
  authorities := c.authorities.val.map (fun p => (bytes p.1, bytes p.2))
  rttMilliseconds := c.rtt_milliseconds.val
  settingsProcessingMilliseconds := c.settings_processing_milliseconds.val
  reservedStreamLimit := c.reserved_stream_limit.val
  queuedOutputLimit := c.queued_output_limit.val
  outstandingSettingsLimit := c.outstanding_settings_limit.val
  fieldBlockLimit := c.field_block_limit.val
  storedStreamLimit := c.stored_stream_limit.val
  receiveBufferLimit := c.receive_buffer_limit.val
  queuedOutputByteLimit := c.queued_output_byte_limit.val
  hpack := hpack

/-- The documented maxima the engine allocates within: record budgets up to
`MAX_RECORDS` (2^24) and octet budgets up to `MAX_OCTETS` (2^60). -/
def Addressable (c : fictionet_engine_http2.Config B) : Prop :=
  c.queued_output_limit.val ≤ 2 ^ 24 ∧ c.stored_stream_limit.val ≤ 2 ^ 24 ∧
    c.outstanding_settings_limit.val ≤ 2 ^ 24 ∧ c.queued_output_byte_limit.val ≤ 2 ^ 60 ∧
    c.receive_buffer_limit.val ≤ 2 ^ 60 ∧ c.field_block_limit.val ≤ 2 ^ 60

/-- What the spec's `initial` accepts. -/
def Usable (c : fictionet_engine_http2.Config B) : Prop :=
  (settings c.ours).Valid = true ∧ 0 < c.queued_output_limit.val ∧
    65535 ≤ c.receive_buffer_limit.val ∧ 36 ≤ c.queued_output_byte_limit.val ∧
    0 < c.outstanding_settings_limit.val

instance (c : fictionet_engine_http2.Config B) : Decidable (Usable c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The constructor's guard, read on numbers. -/
theorem guard_iff (c : fictionet_engine_http2.Config B) :
    ((((((settings c.ours).Valid && decide (0#usize < c.queued_output_limit)) &&
        decide (65535#u64 ≤ c.receive_buffer_limit)) &&
        decide (36#u64 ≤ c.queued_output_byte_limit)) &&
        decide (0#usize < c.outstanding_settings_limit)) &&
        (((((decide (c.queued_output_limit ≤ fictionet_engine_http2.MAX_RECORDS) &&
          decide (c.stored_stream_limit ≤ fictionet_engine_http2.MAX_RECORDS)) &&
          decide (c.outstanding_settings_limit ≤ fictionet_engine_http2.MAX_RECORDS)) &&
          decide (c.queued_output_byte_limit ≤ fictionet_engine_http2.MAX_OCTETS)) &&
          decide (c.receive_buffer_limit ≤ fictionet_engine_http2.MAX_OCTETS)) &&
          decide (c.field_block_limit ≤ fictionet_engine_http2.MAX_OCTETS))) = true ↔
      Usable c ∧ Addressable c := by
  have hrec : fictionet_engine_http2.MAX_RECORDS = 16777216#usize := by
    unfold fictionet_engine_http2.MAX_RECORDS; rfl
  have hoct : fictionet_engine_http2.MAX_OCTETS = 1152921504606846976#u64 := by
    unfold fictionet_engine_http2.MAX_OCTETS; rfl
  simp [hrec, hoct, Usable, Addressable, UScalar.lt_equiv, UScalar.le_equiv, and_assoc]

theorem start_eq (bytes : B → List UInt8) (hpack : Hpack.Limits)
    (c : fictionet_engine_http2.Config B) :
    (config bytes hpack c).start =
      if Usable c then some {
          engine := { Initial (role c.role) (settings c.ours) with
            rtt := c.rtt_milliseconds.val
            settingsDelay := c.settings_processing_milliseconds.val
            reservedLimit := c.reserved_stream_limit.val
            settingsLimit := c.outstanding_settings_limit.val }
          authorities := c.authorities.val.map (fun p => (bytes p.1, bytes p.2))
          outputLimit := c.queued_output_limit.val
          blockLimit := c.field_block_limit.val
          streamLimit := c.stored_stream_limit.val
          receiveLimit := c.receive_buffer_limit.val
          outputByteLimit := c.queued_output_byte_limit.val
          wire := [.frame (.settings false
            ((Entries (role c.role) (settings c.ours)).map protocolSetting))] }
        else none := by
  unfold Config.start initial
  by_cases h : Usable c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ?_), ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rfl
    · obtain ⟨a, b, d, e, f⟩ := h
      simp only [config, Bool.and_eq_true]
      exact ⟨⟨⟨⟨a, decide_eq_true b⟩, decide_eq_true d⟩, decide_eq_true e⟩, decide_eq_true f⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ?_), ite_eq_right_of_eq_false _ _ (eq_false h)]
    intro hc
    simp only [config, Bool.and_eq_true] at hc
    exact h ⟨hc.1.1.1.1, of_decide_eq_true hc.1.1.1.2, of_decide_eq_true hc.1.1.2,
      of_decide_eq_true hc.1.2, of_decide_eq_true hc.2⟩

/-- The constructor returns for every configuration. It gives an engine
exactly when the spec starts (`Config.start`) and the budgets are within the
documented maxima; that engine is the spec's start state, which meets the
spec's memory bound. -/
theorem starts (bytes : B → List UInt8) (hpack : Hpack.Limits)
    (c : fictionet_engine_http2.Config B) :
    ∃ r, fictionet_engine_http2.Http2.new c = ok r ∧
      (r.isSome ↔ ((config bytes hpack c).start.isSome ∧ Addressable c)) ∧
      ∀ x, r = some x → ∃ a, (config bytes hpack c).start = some a ∧
        Represents bytes x a ∧ Memory.Bounded a := by
  have hstart := start_eq bytes hpack c
  have hguard := guard_iff c
  by_cases hgood : Usable c ∧ Addressable c
  · obtain ⟨hu, hq, hst, hos, hob, hrb, hfb⟩ := hgood
    have hu' := hu
    obtain ⟨hv, hq0, hr0, hb0, hs0⟩ := hu'
    simp only [hu, ↓reduceIte] at hstart
    have hmax := usize_big
    obtain ⟨q, hqc, hqv⟩ : ∃ q : Usize, fictionet_engine_http2.queue_capacity
        c.queued_output_limit c.stored_stream_limit = ok q ∧
        q.val = c.queued_output_limit.val + 2 * (c.stored_stream_limit.val + 4) := by
      unfold fictionet_engine_http2.queue_capacity
      obtain ⟨i, hi, hiv⟩ := usize_add c.stored_stream_limit 4#usize
        (by rw [UScalar.max_USize_eq]; simp; omega)
      replace hiv : i.val = c.stored_stream_limit.val + 4 := by rw [hiv]; rfl
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#usize) (y := i)
        (by rw [UScalar.max_USize_eq]; simp; omega))
      replace hjv : j.val = 2 * i.val := by rw [hjv]; rfl
      obtain ⟨k, hk, hkv⟩ := usize_add c.queued_output_limit j
        (by rw [UScalar.max_USize_eq, hjv]; omega)
      refine ⟨k, by simp [hi, hj, hk], ?_⟩
      rw [hkv, hjv, hiv]
    obtain ⟨u, hu0, huh, hul⟩ := with_capacity_spec (T := fictionet_engine_http2.Unacked)
      c.outstanding_settings_limit
    obtain ⟨u1, hu1, hu1h, hu1l, -⟩ :=
      push_spec u [] ({ values := c.ours, sent_at := 0#u64 } : fictionet_engine_http2.Unacked)
        huh (by simp [hul]; omega)
    obtain ⟨w, hw, hwh, hwl⟩ := with_capacity_spec (T := fictionet_engine_http2.Transmission) q
    obtain ⟨w1, hw1, hw1h, hw1l, -⟩ :=
      push_spec w [] (fictionet_engine_http2.Transmission.Settings c.ours) hwh
        (by simp [hwl, hqv])
    obtain ⟨k, hk, hkv⟩ := entry_count_spec c.role c.ours
    have hk6 : (Entries (role c.role) (settings c.ours)).length ≤ 6 := by
      cases c.role <;> cases hm : c.ours.max_concurrent_streams <;>
        cases hl : c.ours.max_header_list_size <;> simp [Entries, role, settings, hm, hl]
    obtain ⟨qb, hqb, hqbv⟩ := ok_of_spec (UScalar.mul_spec (x := 6#u64) (y := k)
      (by rw [hkv]; scalar_tac))
    obtain ⟨po, hpo, -⟩ := new_loop0_spec 8 (alloc.vec.Vec.with_capacity Usize
      fictionet_engine_http2.PING_LIMIT) (by simp [alloc.vec.Vec.with_capacity])
      (by simp [alloc.vec.Vec.with_capacity])
    obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.mul_spec (x := fictionet_engine_http2.PING_LIMIT)
      (y := c.stored_stream_limit) (by rw [ping_limit_eq, UScalar.max_USize_eq]; simp; omega))
    obtain ⟨pc, hpc, -⟩ := new_loop1_spec c.stored_stream_limit
      (by rw [UScalar.max_USize_eq]; omega)
      (8 * c.stored_stream_limit.val) (alloc.vec.Vec.with_capacity U32 i1) 0#usize (by simp)
      (by simp) (by simp [alloc.vec.Vec.with_capacity]; omega)
    obtain ⟨t, ht, hth⟩ := streams_with_capacity_spec c.stored_stream_limit
    obtain ⟨ev, hev, hevh, hevl⟩ := with_capacity_spec (T := fictionet_engine_http2.Event) q
    obtain ⟨s0, hs0i, hs0v⟩ := initial_spec
    unfold fictionet_engine_http2.Http2.new
    simp only [settings_valid_spec, bind_ok]
    split
    rotate_left
    · rename_i hc
      exact absurd (hguard.mpr ⟨hu, hq, hst, hos, hob, hrb, hfb⟩) hc
    simp only [hqc, hu0, hu1, hw, hw1, hk, hqb, hpo, hi1, hpc, ht, hev, hs0i, bind_ok]
    refine ⟨_, rfl, ?_, fun x' hx' => ?_⟩
    · rw [hstart]
      exact ⟨fun _ => ⟨rfl, hq, hst, hos, hob, hrb, hfb⟩, fun _ => rfl⟩
    cases hx'
    refine ⟨_, hstart, ?_, (Memory.start_bounded _ _ hstart).1⟩
    exact {
      role := rfl
      table := ⟨∅, rfl, hth⟩
      localHigh := rfl
      remoteHigh := rfl
      peerSettings := hs0v.symm
      localSettings := hs0v.symm
      unacked := ⟨_, hu1h, rfl, rfl, rfl⟩
      waiting := rfl
      sendWindow := initial_window_val.symm
      recvWindow := initial_window_val.symm
      owed := rfl
      prefaceReceived := rfl
      failure := rfl
      goawaySent := rfl
      goawayReceived := rfl
      transportClosed := rfl
      block := rfl
      settingsAcked := rfl
      now := rfl
      rtt := rfl
      settingsDelay := rfl
      firstGoawayAt := rfl
      reservedLimit := rfl
      settingsLimit := rfl
      pings := by simp [Initial]
      pingClosed := by simp [Initial]
      authorities := rfl
      wire := ⟨_, hw1h, rfl⟩
      events := ⟨[], hevh, rfl⟩
      processFields := rfl
      fragments := rfl
      content := ⟨∅, rfl, fun k => by simp⟩
      prefaceDrained := rfl
      outputLimit := rfl
      blockLimit := rfl
      streamLimit := rfl
      receiveLimit := rfl
      outputByteLimit := rfl
      queuedBytes := by
        simp [queuedBytes, transmissionBytes, settings_payload_length, hqbv, hkv]
      contentBytes := rfl
      wireRoom := by simp [hw1l, hwl, hqv, queueCapacity]
      eventRoom := by simp [hevl, hqv, queueCapacity] }
  · refine ⟨none, ?_, ?_, fun x hx => by cases hx⟩
    · unfold fictionet_engine_http2.Http2.new
      simp only [settings_valid_spec, bind_ok]
      split
      · rename_i hc
        exact absurd (hguard.mp hc) hgood
      · rfl
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
      intro hs ha
      apply hgood
      refine ⟨?_, ha⟩
      rw [hstart] at hs
      split at hs
      · assumption
      · cases hs

end Http2EngineStarts
