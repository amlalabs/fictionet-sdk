import Http3EngineRefines.Steps

/-! # Owed QPACK feedback

A Stream Cancellation is owed when a request row is abandoned (`abandon`,
RFC 9204 section 4.4.2) and sent by `flushFeedback` once the decoder stream
is open. While owed it is charged to the mandatory budget (`Output.deferred`);
the flush moves that reservation to the queued command, so the charge does
not change. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- The Stream Cancellations the flush queues on decoder stream `d`. -/
def cancels (d : U64) (ids : List U64) : List fictionet_engine_http3.Lower :=
  ids.map fun i => .StreamCancel d i

theorem cancels_lower (d : U64) (ids : List U64) :
    (cancels d ids).map (lower c) = (ids.map owed).map fun item => .decoder d.val item.1 := by
  induction ids with
  | nil => rfl
  | cons i rest ih => simp only [cancels, List.map_cons] at ih ⊢; rw [ih]; rfl

theorem cancels_application (d : U64) (ids : List U64) :
    Output.applicationCharge ((cancels d ids).map (lower c)) = 0 := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    simp only [cancels, List.map_cons] at ih ⊢
    rw [app_cons, ih]
    simp [lower, Output.Mandatory]

theorem cancels_mandatory (d : U64) (ids : List U64) :
    Output.mandatoryCharge ((cancels d ids).map (lower c)) = ids.length := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    simp only [cancels, List.map_cons, List.length_cons] at ih ⊢
    rw [man_cons, ih]
    simp [lower, Output.Mandatory, Output.lower]
    omega

theorem cancels_items (d : U64) (ids : List U64) :
    Output.applicationItems ((cancels d ids).map (lower c)) = 0 := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    simp only [cancels, List.map_cons] at ih ⊢
    rw [items_cons, ih]
    simp [lower, Output.Mandatory]

theorem decoder_items (d : Nat) (fs : List (Http3Engine.DecoderInstr × Nat)) :
    Output.applicationItems (fs.map fun item => Http3Engine.Lower.decoder d item.1) = 0 := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.map_cons]
    rw [items_cons, ih]
    simp [Output.Mandatory]

/-- The flush adds no application command. -/
theorem flush_items (b : Http3Engine.Connection) :
    Output.applicationItems (Http3Engine.flushFeedback b).lower = Output.applicationItems b.lower := by
  unfold Http3Engine.flushFeedback
  cases b.localDecoder with
  | none => rfl
  | some d =>
    simp only
    split
    · split
      · rfl
      · simp only [Http3Engine.emit]
        rw [items_snoc]
        simp [Output.Mandatory]
    · simp only [Http3Engine.emit]
      rw [Output.applicationItems_append, decoder_items]; rfl

theorem decoder_charges (d : Nat) (fs : List (Http3Engine.DecoderInstr × Nat)) :
    Output.applicationCharge (fs.map fun item => Http3Engine.Lower.decoder d item.1) = 0 ∧
      Output.mandatoryCharge (fs.map fun item => Http3Engine.Lower.decoder d item.1) = fs.length := by
  induction fs with
  | nil => exact ⟨rfl, rfl⟩
  | cons f rest ih =>
    simp only [List.map_cons, List.length_cons]
    rw [app_cons, man_cons, ih.1, ih.2]
    simp [Output.Mandatory, Output.lower]
    omega

/-- The flush moves owed feedback onto the command queue: the application
charge, the mandatory charge with the deferred duties, the notifications and
the retained sections stay. -/
theorem flush_charges (b : Http3Engine.Connection) (fs : List (Http3Engine.DecoderInstr × Nat))
    {k tc ec : Nat}
    (hb : b.qpack = { feedback := fs, encoding := { capacity := ec }, decoding := { insertCount := k, capacity := tc }, reportedReceived := k }) :
    Output.applicationCharge (Http3Engine.flushFeedback b).lower = Output.applicationCharge b.lower ∧
      Output.mandatoryCharge (Http3Engine.flushFeedback b).lower + Output.deferred (Http3Engine.flushFeedback b) =
        Output.mandatoryCharge b.lower + Output.deferred b ∧
      (Http3Engine.flushFeedback b).upper = b.upper ∧
      (Http3Engine.flushFeedback b).qpack.outstanding = [] ∧
      (Http3Engine.flushFeedback b).closed = b.closed ∧
      (Http3Engine.flushFeedback b).streams = b.streams := by
  unfold Http3Engine.flushFeedback
  cases hd : b.localDecoder with
  | none => simp [hb]
  | some d =>
    simp only
    cases fs with
    | nil => simp [hb]
    | cons f rest =>
      rw [hb]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hA, hM⟩ := decoder_charges d (f :: rest)
      refine ⟨?_, ?_, by simp [Http3Engine.emit], by simp [Http3Engine.emit], by simp [Http3Engine.emit],
        by simp [Http3Engine.emit]⟩
      · simp only [Http3Engine.emit, List.append_nil]
        rw [Output.applicationCharge_append, hA]; rfl
      · simp only [Http3Engine.emit, List.append_nil]
        rw [Output.mandatoryCharge_append, hM]
        simp [Output.deferred, hb]
        omega

theorem chargeOf_flush {ch : fictionet_engine_http3.Charge} {b : Http3Engine.Connection}
    {fs : List (Http3Engine.DecoderInstr × Nat)} (hc : ChargeOf ch b) {k tc ec : Nat}
    (hb : b.qpack = { feedback := fs, encoding := { capacity := ec }, decoding := { insertCount := k, capacity := tc }, reportedReceived := k }) :
    ChargeOf ch (Http3Engine.flushFeedback b) := by
  obtain ⟨fA, fM, fU, fO, _, _⟩ := flush_charges b fs hb
  obtain ⟨cA, cM, cU, _, cAI, cUI⟩ := hc
  refine ⟨by rw [fA]; exact cA, by rw [fM]; exact cM, by rw [fU]; exact cU, ?_,
    by rw [flush_items]; exact cAI, by rw [fU]; exact cUI⟩
  rw [fO]; rfl

theorem bounded_of_flush {cap : Output.Capacity} {b : Http3Engine.Connection}
    {fs : List (Http3Engine.DecoderInstr × Nat)} {k tc ec : Nat}
    (hb : b.qpack = { feedback := fs, encoding := { capacity := ec }, decoding := { insertCount := k, capacity := tc }, reportedReceived := k })
    (bnd : Output.Bounded cap (Http3Engine.flushFeedback b)) : Output.Bounded cap b := by
  obtain ⟨fA, fM, fU, _, _, _⟩ := flush_charges b fs hb
  obtain ⟨b1, b2, b3, _, b5, b6⟩ := bnd
  refine ⟨by rw [← fA]; exact b1, by rw [← fM]; exact b2, by rw [← fU]; exact b3, ?_,
    by rw [← flush_items]; exact b5, by rw [← fU]; exact b6⟩
  rw [hb]; simp [Http3Engine.outstandingStorage]

/-- The loop moves every owed stream, oldest first, onto the command queue. -/
theorem move_feedback_loop_spec {F L : Usize} (d : U64) (count : Usize) :
    ∀ (ids : List U64) (fb : fictionet_core.deque.Deque U64 F)
      (lo : fictionet_core.deque.Deque fictionet_engine_http3.Lower L) (xs : List fictionet_engine_http3.Lower)
      (k : Usize), DequeProofs.Holds fb ids → DequeProofs.Holds lo xs → xs.length + ids.length ≤ L.val →
      k.val + ids.length = count.val →
      ∃ fb' lo', fictionet_engine_http3.move_feedback_loop fb lo d count k = ok (fb', lo') ∧
        DequeProofs.Holds fb' [] ∧ DequeProofs.Holds lo' (xs ++ cancels d ids)
  | [], fb, lo, xs, k, hf, hl, _, hk => by
    unfold fictionet_engine_http3.move_feedback_loop
    have : ¬ k < count := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; simp at hk; omega
    exact ⟨fb, lo, by simp only [this, ↓reduceIte], hf, by simpa [cancels] using hl⟩
  | i :: rest, fb, lo, xs, k, hf, hl, hroom, hk => by
    unfold fictionet_engine_http3.move_feedback_loop
    simp only [List.length_cons] at hroom hk
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨fb1, hp, hf1⟩ := DequeProofs.pop_front_spec fb (i :: rest) hf
    obtain ⟨r, lo1, hpush, hpl⟩ := DequeProofs.push_back_spec lo xs hl (.StreamCancel d i)
    rcases hpl with ⟨_, _, hl1⟩ | ⟨hfull, _, _⟩
    swap; · omega
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    obtain ⟨fb', lo', hrun, hf', hl'⟩ := move_feedback_loop_spec d count rest fb1 lo1
      (xs ++ [.StreamCancel d i]) k1 (by simpa using hf1) hl1 (by simp; omega) (by omega)
    refine ⟨fb', lo', ?_, hf', by simpa [cancels] using hl'⟩
    simp [hlt, hp, hpush, hk1, hrun]

/-- `flushFeedback` of a related state: with the decoder stream open, the
owed Stream Cancellations join the command queue and the charge stays. The
commands fit (`fit`) when the state is within the capacity. -/
theorem flush_core (h : Core c s a)
    (fit : Output.applicationItems a.lower ≤ (capacity s.config).lowerItems ∧
      Output.mandatoryCharge a.lower + Output.deferred a ≤ (capacity s.config).mandatory) :
    ∃ s', Http3.flush_feedback s = ok s' ∧ s'.config = s.config ∧ s'.charge = s.charge ∧
      Core c s' (Http3Engine.flushFeedback a) := by
  obtain ⟨ids, hids, hfa⟩ := h.feedbackHeld
  have hq := h.unfilled.qpack
  have hld := h.localDecoder
  cases hd : s.local_decoder with
  | none =>
    rw [hd] at hld
    simp only [Option.map_none] at hld
    have e : Http3Engine.flushFeedback a = a := by unfold Http3Engine.flushFeedback; rw [hld]
    rw [e]
    exact ⟨s, by unfold Http3.flush_feedback; rw [hd], rfl, rfl, h⟩
  | some d =>
    rw [hd] at hld
    simp only [Option.map_some] at hld
    obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
    have hdef := deferred_feedback h
    rw [hfa, List.length_map] at hdef
    have room : xs.length + ids.length ≤ LOWER.val := by
      have := length_le_items c xs
      rw [← hxa] at this
      have := h.fits.lower
      simp only [capacity] at fit
      omega
    obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.feedback ids hids
    obtain ⟨fb', lo', hrun, hf', hl'⟩ := move_feedback_loop_spec d n ids s.feedback s.lower xs 0#usize
      hids hxs room (by simp [hnv])
    have run : fictionet_engine_http3.move_feedback s.feedback s.lower d = ok (fb', lo') := by
      unfold fictionet_engine_http3.move_feedback
      rw [hn, bind_ok]; exact hrun
    -- the spec's flush
    set ic := a.qpack.decoding.insertCount with hic
    have hqa : a.qpack =
        { feedback := ids.map owed, encoding := { capacity := a.qpack.encoding.capacity },
          decoding := { insertCount := ic, capacity := a.qpack.decoding.capacity },
          reportedReceived := ic } := by
      rw [hq, hfa]
    have runs : Http3.flush_feedback s = ok { s with lower := lo', feedback := fb' } := by
      unfold Http3.flush_feedback; rw [hd]; simp [run]
    cases ids with
    | nil =>
      have e : Http3Engine.flushFeedback a = a := by
        unfold Http3Engine.flushFeedback
        rw [hld]
        dsimp only
        rw [hqa]
        simp
      rw [e]
      exact ⟨_, runs, rfl, rfl, { h with
        lowerHeld := ⟨xs, by simpa [cancels] using hl', hxa⟩
        feedbackHeld := ⟨[], hf', hfa⟩ }⟩
    | cons i rest =>
      have hfold : ∀ (f : Nat → Http3Engine.DecoderInstr × Nat → Nat), (∀ r j, f r (owed j) = r) →
          ∀ (l : List U64) (r : Nat), (l.map owed).foldl f r = r := by
        intro f hf l
        induction l with
        | nil => intro r; rfl
        | cons j js ih => intro r; simp only [List.map_cons, List.foldl_cons, hf]; exact ih r
      have e : Http3Engine.flushFeedback a =
          { a with lower := a.lower ++ (cancels d (i :: rest)).map (lower c), qpack := { a.qpack with feedback := [] } } := by
        unfold Http3Engine.flushFeedback
        rw [hld]
        dsimp only
        rw [hqa]
        dsimp only
        rw [show ((i :: rest).map owed).isEmpty = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfold _ (fun r j => rfl), cancels_lower]
        simp [Http3Engine.emit, Http3Engine.acceptedFloor]
      rw [e]
      refine ⟨_, runs, rfl, rfl, { h with
        lowerHeld := ⟨xs ++ cancels d (i :: rest), hl', by simp [hxa]⟩
        application := by
          rw [Output.applicationCharge_append, cancels_application, h.application]; rfl
        applicationItems := by
          rw [Output.applicationItems_append, cancels_items, h.applicationItems]; rfl
        mandatory := by
          rw [Output.mandatoryCharge_append, cancels_mandatory, h.mandatory, hdef]
          simp [Output.deferred, h.unfilled.deferred]
        feedbackHeld := ⟨[], hf', rfl⟩
        unfilled := { h.unfilled with qpack := by rw [hq] }
        insertCount := h.insertCount
        decoderCapacity := h.decoderCapacity
        encoderCapacity := h.encoderCapacity
        barriers := by
          intro hr out hout
          simp only [List.mem_append] at hout
          rcases hout with hout | hout
          · exact h.barriers hr out hout
          · rw [cancels_lower] at hout
            simp only [List.mem_map] at hout
            obtain ⟨_, _, rfl⟩ := hout
            rfl }⟩

end Http3EngineRefines
