import Http3EngineRefines.Terminal
import Http3EngineRefines.Feedback

/-! # The application sends one owed decoder instruction

Both sides of `prepare_live` for `feedback` (RFC 9204 section 4.4,
`feedbackOne`). With the local decoder stream open, the first owed Stream
Cancellation for the stream (section 4.4.2, owed by `abandon`) leaves the
owed feedback and is queued on the decoder stream; its reservation moves
with it, so the charge does not change. Everything else has no step:
nothing owed for that stream, no decoder stream, a Section Acknowledgment
(none is owed: the owed feedback is exactly `Core.feedbackHeld`'s
cancellations), and an Insert Count Increment (section 4.4.3: the decoding
table is the initial one, `Unfilled.qpack`, so no insertion is unreported).
The Insert Count Increment case is re-proved against the real decoding
table when the engine reads encoder instructions (brief step 3d). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## The owed list -/

theorem owed_inj {x y : U64} : owed x = owed y ↔ x = y := by
  constructor
  · intro h
    simp only [owed, Prod.mk.injEq, Qpack.DecoderInstr.streamCancel.injEq, and_true] at h
    exact UScalar.eq_of_val_eq h
  · rintro rfl; rfl

/-- The first owed Stream Cancellation for `x`, as `feedbackOne` finds it. -/
theorem find_owed (x : U64) : ∀ ids : List U64,
    (ids.map owed).find? (fun item => item.1 == Qpack.DecoderInstr.streamCancel x.val) =
      if x ∈ ids then some (owed x) else none
  | [] => rfl
  | j :: js => by
    by_cases hj : j = x
    · subst hj; simp [owed]
    · have hv : j.val ≠ x.val := fun e => hj (UScalar.eq_of_val_eq e)
      have hx : x ≠ j := fun e => hj e.symm
      simp only [List.map_cons, List.find?_cons, List.mem_cons, hx, false_or]
      have : ((owed j).1 == Qpack.DecoderInstr.streamCancel x.val) = false := by
        simp [owed, hv]
      rw [this]
      exact find_owed x js

theorem erase_map_owed (x : U64) : ∀ ids : List U64, (ids.map owed).erase (owed x) = (ids.erase x).map owed
  | [] => rfl
  | j :: js => by
    by_cases hj : j = x
    · subst hj; simp
    · have hne : (owed j == owed x) = false := by simp [owed_inj, hj]
      have hne' : (j == x) = false := by simp [hj]
      simp only [List.map_cons, List.erase_cons, hne, hne', Bool.false_eq_true, ↓reduceIte]
      rw [erase_map_owed x js]

/-- Erasing the first `x` is erasing at its first position. -/
theorem erase_first (x : U64) : ∀ (ids : List U64) (r : Nat), ids[r]? = some x →
    (∀ j, j < r → ids[j]? ≠ some x) → ids.erase x = ids.eraseIdx r
  | [], r, h, _ => by simp at h
  | j :: js, 0, h, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | j :: js, r + 1, h, before => by
    have hj : (j == x) = false := by
      have : j ≠ x := fun e => before 0 (by omega) (by simp [e])
      simp [this]
    simp only [List.erase_cons, hj, Bool.false_eq_true, ↓reduceIte, List.eraseIdx_cons_succ]
    rw [erase_first x js r (by simpa using h) (fun i hi => by simpa using before (i + 1) (by omega))]

/-! ## The two loops -/

/-- `owed_position` gives the first position of `x`, or the length. -/
theorem owed_position_loop_spec {F : Usize} (fb : fictionet_core.deque.Deque U64 F) (ids : List U64)
    (hf : DequeProofs.Holds fb ids) (x count : _) (hc : count.val = ids.length) :
    ∀ (n : Nat) (k : Usize), count.val - k.val = n → k.val ≤ count.val →
      (∀ j, j < k.val → ids[j]? ≠ some x) →
      ∃ r : Usize, fictionet_engine_http3.owed_position_loop fb x count k = ok r ∧
        (∀ j, j < r.val → ids[j]? ≠ some x) ∧ (r.val < ids.length → ids[r.val]? = some x) ∧
        r.val ≤ ids.length := by
  intro n
  induction n with
  | zero =>
    intro k hn hk before
    unfold fictionet_engine_http3.owed_position_loop
    have hnot : ¬ k < count := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; omega
    refine ⟨count, by simp only [hnot, ↓reduceIte], fun j hj => before j (by omega), by omega, by omega⟩
  | succ m ih =>
    intro k hn hk before
    unfold fictionet_engine_http3.owed_position_loop
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hkl : k.val < ids.length := by omega
    have hget := DequeProofs.get_spec fb ids hf k
    rw [List.getElem?_eq_getElem hkl] at hget
    by_cases heq : ids[k.val] = x
    · refine ⟨k, by simp [hlt, hget, heq], before, fun _ => by rw [List.getElem?_eq_getElem hkl, heq], by omega⟩
    · obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
      obtain ⟨r, hr, hp⟩ := ih k1 (by omega) (by omega) (fun j hj => by
        by_cases hjk : j = k.val
        · subst hjk; rw [List.getElem?_eq_getElem hkl]; simpa using heq
        · exact before j (by omega))
      exact ⟨r, by simp [hlt, hget, heq, hk1, hr], hp⟩

/-- `owed_position` of a held list. -/
theorem owed_position_spec {F : Usize} (fb : fictionet_core.deque.Deque U64 F) (ids : List U64)
    (hf : DequeProofs.Holds fb ids) (x : U64) :
    ∃ r : Usize, fictionet_engine_http3.owed_position fb x = ok r ∧
      (∀ j, j < r.val → ids[j]? ≠ some x) ∧ (r.val < ids.length → ids[r.val]? = some x) ∧
      r.val ≤ ids.length := by
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec fb ids hf
  obtain ⟨r, hr, hp⟩ := owed_position_loop_spec fb ids hf x n hnv _ 0#usize rfl (by simp)
    (fun j hj => by simp at hj)
  exact ⟨r, by unfold fictionet_engine_http3.owed_position; rw [hn, bind_ok]; exact hr, hp⟩

/-- `erase_owed`'s loop: `rest` still to turn, `done` already requeued. -/
theorem erase_owed_loop_spec {F : Usize} (at_ count : Usize) :
    ∀ (rest done : List U64) (fb : fictionet_core.deque.Deque U64 F) (k : Usize),
      DequeProofs.Holds fb (rest ++ done) → k.val + rest.length = count.val →
      ∃ fb', fictionet_engine_http3.erase_owed_loop fb at_ count k = ok fb' ∧
        DequeProofs.Holds fb' (done ++ if k.val ≤ at_.val then rest.eraseIdx (at_.val - k.val) else rest)
  | [], done, fb, k, hf, hk => by
    unfold fictionet_engine_http3.erase_owed_loop
    have hnot : ¬ k < count := by intro h'; have := (UScalar.lt_equiv _ _).mp h'; simp at hk; omega
    refine ⟨fb, by simp only [hnot, ↓reduceIte], ?_⟩
    simpa using hf
  | r :: rs, done, fb, k, hf, hk => by
    unfold fictionet_engine_http3.erase_owed_loop
    simp only [List.length_cons] at hk
    have hlt : k < count := (UScalar.lt_equiv _ _).mpr (by omega)
    have hlen := hf.2.1
    obtain ⟨fb1, hp, hf1⟩ := DequeProofs.pop_front_spec fb (r :: rs ++ done) hf
    simp only [List.cons_append, List.head?_cons, List.tail_cons] at hp hf1
    obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
    have hk1v' : k1.val = k.val + 1 := by rw [hk1v]; rfl
    by_cases hka : k = at_
    · subst hka
      obtain ⟨fb', hrun, hf'⟩ := erase_owed_loop_spec k count rs done fb1 k1 hf1 (by omega)
      refine ⟨fb', by simp [hlt, hp, hk1, hrun], ?_⟩
      have hno : ¬ k1.val ≤ k.val := by omega
      simp only [hno, ↓reduceIte] at hf'
      simpa using hf'
    · have hne : k.val ≠ at_.val := fun e => hka (UScalar.eq_of_val_eq e)
      obtain ⟨res, fb2, hpush, hpl⟩ := DequeProofs.push_back_spec fb1 (rs ++ done) hf1 r
      rcases hpl with ⟨_, _, hf2⟩ | ⟨hfull, _, _⟩
      swap; · simp only [List.length_append, List.length_cons] at hlen hfull; omega
      obtain ⟨fb', hrun, hf'⟩ := erase_owed_loop_spec at_ count rs (done ++ [r]) fb2 k1
        (by simpa using hf2) (by omega)
      have hbne : (k != at_) = true := by simp [hka]
      refine ⟨fb', by simp [hlt, hp, hbne, hpush, hk1, hrun], ?_⟩
      by_cases hle : k.val ≤ at_.val
      · have hle1 : k1.val ≤ at_.val := by omega
        have hsub : at_.val - k.val = (at_.val - k1.val) + 1 := by omega
        simp only [hle1, ↓reduceIte] at hf'
        simp only [hle, ↓reduceIte, hsub, List.eraseIdx_cons_succ]
        simpa using hf'
      · have hle1 : ¬ k1.val ≤ at_.val := by omega
        simp only [hle1, ↓reduceIte] at hf'
        simp only [hle, ↓reduceIte]
        simpa using hf'

/-- `erase_owed` forgets the entry at `at_`. -/
theorem erase_owed_spec {F : Usize} (fb : fictionet_core.deque.Deque U64 F) (ids : List U64)
    (hf : DequeProofs.Holds fb ids) (at_ : Usize) :
    ∃ fb', fictionet_engine_http3.erase_owed fb at_ = ok fb' ∧ DequeProofs.Holds fb' (ids.eraseIdx at_.val) := by
  obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec fb ids hf
  obtain ⟨fb', hrun, hf'⟩ := erase_owed_loop_spec at_ n ids [] fb 0#usize (by simpa using hf) (by simp [hnv])
  refine ⟨fb', by unfold fictionet_engine_http3.erase_owed; rw [hn, bind_ok]; exact hrun, ?_⟩
  simpa using hf'

/-! ## The spec's step -/

/-- `feedbackOne`'s successor for an owed Stream Cancellation of `x` on the
decoder stream `d`, with `ids` owed: the first `x` leaves the owed list and
the instruction is queued. -/
def sentOne (a : Http3Engine.Connection) (d x : U64) (ids : List U64) : Http3Engine.Connection :=
  Http3Engine.emit { a with qpack := { a.qpack with feedback := (ids.erase x).map owed } }
    [.decoder d.val (.streamCancel x.val)] []

theorem feedback_one_cancel {d x : U64} {ids : List U64} (hd : a.localDecoder = some d.val)
    (hf : a.qpack.feedback = ids.map owed) (hx : x ∈ ids) :
    Http3Engine.feedbackOne a (.streamCancel x.val) = some (sentOne a d x ids) := by
  have hfind := find_owed x ids
  simp only [hx, ↓reduceIte] at hfind
  rw [← hf] at hfind
  have herase := erase_map_owed x ids
  rw [← hf] at herase
  simp only [Http3Engine.feedbackOne, hd, Option.bind_eq_bind, Option.bind_some, hfind]
  simp only [sentOne, hd]
  have hsame : ¬ ((owed x).1 ≠ Qpack.DecoderInstr.streamCancel x.val) := fun hn => hn rfl
  simp only [hsame, ↓reduceIte]
  rw [herase]

theorem feedback_one_absent {d x : U64} {ids : List U64} (hd : a.localDecoder = some d.val)
    (hf : a.qpack.feedback = ids.map owed) (hx : x ∉ ids) :
    Http3Engine.feedbackOne a (.streamCancel x.val) = none := by
  have hfind := find_owed x ids
  simp only [hx, ↓reduceIte] at hfind
  rw [← hf] at hfind
  simp only [Http3Engine.feedbackOne, hd, Option.bind_eq_bind, Option.bind_some, hfind]
  rfl

theorem feedback_one_ack {d : U64} {ids : List U64} (hd : a.localDecoder = some d.val)
    (hf : a.qpack.feedback = ids.map owed) (x : Nat) :
    Http3Engine.feedbackOne a (.sectionAck x) = none := by
  have hfind : a.qpack.feedback.find? (fun item => item.1 == Qpack.DecoderInstr.sectionAck x) = none := by
    rw [hf, List.find?_eq_none]
    intro item hi
    simp only [List.mem_map] at hi
    obtain ⟨j, -, rfl⟩ := hi
    simp [owed]
  simp only [Http3Engine.feedbackOne, hd, Option.bind_eq_bind, Option.bind_some, hfind]
  rfl

theorem feedback_one_increment (h : Core c s a) (x : Nat) :
    Http3Engine.feedbackOne a (.insertCountIncrement x) = none := by
  have hq := h.unfilled.qpack
  unfold Http3Engine.feedbackOne
  cases a.localDecoder with
  | none => rfl
  | some d =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hq]
    split
    · rfl
    · rename_i hc
      exfalso
      simp at hc

/-! ## The charge and the commit -/

theorem sent_lower (c : Http3Engine.Config) (d x : U64) :
    lower c (.StreamCancel d x) = .decoder d.val (.streamCancel x.val) := by
  have := cancels_lower (c := c) d [x]
  simpa [cancels, owed] using this

/-- The successor's charge terms: the queued instruction carries the
reservation the owed one held. -/
theorem sent_charges (h : Core c s a) {d x : U64} {ids : List U64}
    (hf : a.qpack.feedback = ids.map owed) (hx : x ∈ ids) :
    Output.applicationCharge (sentOne a d x ids).lower = Output.applicationCharge a.lower ∧
      Output.applicationItems (sentOne a d x ids).lower = Output.applicationItems a.lower ∧
      Output.mandatoryCharge (sentOne a d x ids).lower + Output.deferred (sentOne a d x ids) =
        Output.mandatoryCharge a.lower + Output.deferred a ∧
      (sentOne a d x ids).upper = a.upper ∧ (sentOne a d x ids).qpack.outstanding = a.qpack.outstanding := by
  have hdef := deferred_feedback h
  rw [hf, List.length_map] at hdef
  have hdef' : Output.deferred (sentOne a d x ids) = (ids.erase x).length := by
    simp [Output.deferred, sentOne, Http3Engine.emit, h.unfilled.deferred]
  have hlen := List.length_erase_of_mem hx
  have hpos : 0 < ids.length := List.length_pos_of_mem hx
  have hA := cancels_application (c := c) d [x]
  have hI := cancels_items (c := c) d [x]
  have hM := cancels_mandatory (c := c) d [x]
  have hl : (cancels d [x]).map (lower c) = [.decoder d.val (.streamCancel x.val)] := by
    simp [cancels, sent_lower]
  rw [hl] at hA hI hM
  refine ⟨?_, ?_, ?_, by simp [sentOne, Http3Engine.emit], by simp [sentOne, Http3Engine.emit]⟩
  · simp only [sentOne, Http3Engine.emit]
    rw [Output.applicationCharge_append, hA]; rfl
  · simp only [sentOne, Http3Engine.emit]
    rw [Output.applicationItems_append, hI]; rfl
  · rw [hdef', hdef]
    simp only [sentOne, Http3Engine.emit]
    rw [Output.mandatoryCharge_append, hM]
    simp only [List.length_singleton] at hlen ⊢
    omega

theorem sent_chargeOf (h : Core c s a) {d x : U64} {ids : List U64}
    (hf : a.qpack.feedback = ids.map owed) (hx : x ∈ ids) : ChargeOf s.charge (sentOne a d x ids) := by
  obtain ⟨hA, hI, hM, hU, hO⟩ := sent_charges h hf hx
  refine ⟨by rw [hA]; exact h.application, by rw [hM]; exact h.mandatory, by rw [hU]; exact h.upperCharge,
    ?_, by rw [hI]; exact h.applicationItems, by rw [hU]; exact h.upperItems⟩
  rw [hO, h.unfilled.qpack]
  simp [Http3Engine.outstandingStorage]

/-- The commit: the owed entry leaves the deque, the instruction is queued,
and the result is related to `sentOne`. -/
theorem feedback_commit (h : Core c s a) {d x : U64} {ids : List U64} {r : Usize}
    (hids : DequeProofs.Holds s.feedback ids) (hf : a.qpack.feedback = ids.map owed)
    (found : ids[r.val]? = some x) (before : ∀ j, j < r.val → ids[j]? ≠ some x)
    (bnd : Output.Bounded (capacity s.config) (sentOne a d x ids)) :
    ∃ s', Http3.commit s (.Feedback r d x) = ok s' ∧ s'.config = s.config ∧ Core c s' (sentOne a d x ids) := by
  have hx : x ∈ ids := List.mem_of_getElem? found
  obtain ⟨fb', herase, hf'⟩ := erase_owed_spec s.feedback ids hids r
  rw [← erase_first x ids r.val found before] at hf'
  obtain ⟨xs, hxs, hxa⟩ := h.lowerHeld
  obtain ⟨hA, hI, hM, hU, hO⟩ := sent_charges (d := d) h hf hx
  obtain ⟨_, b2, _, _, b5, _⟩ := bnd
  rw [hM] at b2
  rw [hI] at b5
  have hdef := deferred_feedback h
  rw [hf, List.length_map] at hdef
  have hpos := List.length_pos_of_mem hx
  have room : xs.length < LOWER.val := by
    have := length_le_items c xs
    rw [← hxa] at this
    have := h.fits.lower
    simp only [capacity] at b2 b5
    omega
  obtain ⟨res, lo', hpush, hpl⟩ := DequeProofs.push_back_spec s.lower xs hxs (.StreamCancel d x)
  rcases hpl with ⟨_, _, hl'⟩ | ⟨hfull, _, _⟩
  swap; · omega
  have run : Http3.commit s (.Feedback r d x) = ok { s with lower := lo', feedback := fb' } := by
    simp [Http3.commit, herase, hpush]
  have keep : ∀ (q : Http3Engine.QpackState) (l : List (Http3Engine.DecoderInstr × Nat)),
      q = { feedback := q.feedback, encoding := { capacity := q.encoding.capacity }, decoding := { insertCount := q.decoding.insertCount, capacity := q.decoding.capacity }, reportedReceived := q.decoding.insertCount } →
        ({ q with feedback := l } : Http3Engine.QpackState) = { feedback := l, encoding := { capacity := q.encoding.capacity }, decoding := { insertCount := q.decoding.insertCount, capacity := q.decoding.capacity }, reportedReceived := q.decoding.insertCount } := by
    intro q l hq
    rw [hq]
  refine ⟨_, run, rfl, { h with
    lowerHeld := ⟨xs ++ [.StreamCancel d x], hl', by simp [sentOne, Http3Engine.emit, hxa, sent_lower]⟩
    application := by rw [hA]; exact h.application
    applicationItems := by rw [hI]; exact h.applicationItems
    mandatory := by rw [hM]; exact h.mandatory
    feedbackHeld := ⟨ids.erase x, hf', by simp [sentOne, Http3Engine.emit]⟩
    upperHeld := by simpa [sentOne, Http3Engine.emit] using h.upperHeld
    upperCharge := by rw [hU]; exact h.upperCharge
    upperItems := by rw [hU]; exact h.upperItems
    unfilled := { h.unfilled with qpack := keep a.qpack _ h.unfilled.qpack }
    barriers := by
      intro hr out hout
      simp only [sentOne, Http3Engine.emit, List.mem_append, List.mem_singleton] at hout
      rcases hout with hout | rfl
      · exact h.barriers hr out hout
      · rfl }⟩

/-! ## Both sides -/

/-- `feedback`: no step without the decoder stream, for a Section
Acknowledgment, for an Insert Count Increment, or for a stream that is owed
nothing; otherwise the owed Stream Cancellation is sent (`sentOne`). Every
plan names the successor `feedbackOne` gives. -/
theorem live_feedback (h : Rel c s a) (closed : a.closed = false)
    (i : fictionet_engine_http3.DecoderInstruction)
    (ready : Http3Engine.InputReady c a (.feedback (decoderInstr i))) :
    ∃ o, Http3.prepare_live s (.Feedback i) = ok o ∧ Prepared c s a (.feedback (decoderInstr i)) o ∧
      ∀ p, o = some p → ∃ a', Http3Engine.feedbackOne a (decoderInstr i) = some a' ∧
        PreparedTo c s a (.feedback (decoderInstr i)) p a' := by
  have none_step : Http3Engine.feedbackOne a (decoderInstr i) = none →
      Prepared c s a (.feedback (decoderInstr i)) none := fun hn =>
    none_of (fun a' hc => by
      cases hc with
      | feedbackOne _ _ valid => rw [hn] at valid; cases valid) (by simp) (by simp)
  simp only [Http3.prepare_live, Http3.prepare_feedback]
  have hld := h.localDecoder
  obtain ⟨ids, hids, hfa⟩ := h.feedbackHeld
  cases hd : s.local_decoder with
  | none =>
    rw [hd] at hld
    simp only [Option.map_none] at hld
    exact ⟨none, rfl, none_step (by simp [Http3Engine.feedbackOne, hld]), fun _ hp => by cases hp⟩
  | some d =>
    rw [hd] at hld
    simp only [Option.map_some] at hld
    cases i with
    | SectionAck x =>
      exact ⟨none, rfl, none_step (feedback_one_ack hld hfa x.val), fun _ hp => by cases hp⟩
    | InsertCountIncrement x =>
      exact ⟨none, rfl, none_step (feedback_one_increment h.toCore x.val), fun _ hp => by cases hp⟩
    | StreamCancel x =>
      obtain ⟨r, hr, before, found, hle⟩ := owed_position_spec s.feedback ids hids x
      obtain ⟨n, hn, hnv⟩ := DequeProofs.len_spec s.feedback ids hids
      simp only [hr, hn, bind_ok]
      by_cases hlt : r < n
      · have hrl : r.val < ids.length := by have := (UScalar.lt_equiv _ _).mp hlt; omega
        have hfound := found hrl
        have hx : x ∈ ids := List.mem_of_getElem? hfound
        have he := feedback_one_cancel (d := d) hld hfa hx
        have cs := Http3Engine.CoreStep.feedbackOne (c := c) a (sentOne a d x ids)
          (decoderInstr (.StreamCancel x)) he
        have pt := some_to (t := .Feedback r d x) (ch := s.charge) h closed ready cs
          (Or.inl (by simp [sentOne, Http3Engine.emit, closed])) (sent_chargeOf h.toCore hfa hx)
          (feedback_commit h.toCore hids hfa hfound before)
        refine ⟨some (.Feedback r d x, s.charge), by simp [hlt], pt.prepared, fun p hp => ⟨_, he, ?_⟩⟩
        simp only [Option.some.injEq] at hp
        subst hp
        exact pt
      · have hrl : r.val = ids.length := by have := (UScalar.lt_equiv _ _).not.mp hlt; omega
        have hx : x ∉ ids := by
          intro hm
          obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hm
          exact before j (by omega) (by rw [List.getElem?_eq_getElem hj, hjx])
        exact ⟨none, by simp [hlt], none_step (feedback_one_absent hld hfa hx), fun _ hp => by cases hp⟩

/-- Every instruction `feedbackOne` sends from a related state is an owed
Stream Cancellation, so its stream is a 64-bit value. -/
theorem feedback_one_some (h : Core c s a) {i : Http3Engine.DecoderInstr} {next : Http3Engine.Connection}
    (st : Http3Engine.feedbackOne a i = some next) : ∃ x : U64, i = .streamCancel x.val := by
  obtain ⟨ids, hids, hfa⟩ := h.feedbackHeld
  have hld := h.localDecoder
  cases hd : s.local_decoder with
  | none =>
    rw [hd] at hld
    simp only [Option.map_none] at hld
    simp [Http3Engine.feedbackOne, hld] at st
  | some d =>
    rw [hd] at hld
    simp only [Option.map_some] at hld
    cases i with
    | sectionAck x => rw [feedback_one_ack hld hfa x] at st; cases st
    | insertCountIncrement x => rw [feedback_one_increment h x] at st; cases st
    | streamCancel v =>
      by_cases hv : v < 2 ^ 64
      · exact ⟨UScalar.ofNatCore v hv, by simp [UScalar.ofNatCore_val_eq]⟩
      · exfalso
        have hfind : a.qpack.feedback.find? (fun item => item.1 == Qpack.DecoderInstr.streamCancel v) = none := by
          rw [hfa, List.find?_eq_none]
          intro item hi
          simp only [List.mem_map] at hi
          obtain ⟨j, -, rfl⟩ := hi
          have hb : j.val < 2 ^ 64 := j.hBounds
          simp [owed]
          omega
        simp only [Http3Engine.feedbackOne, hld, Option.bind_eq_bind, Option.bind_some, hfind] at st
        cases st

#print axioms live_feedback
#print axioms feedback_one_some

end Http3EngineRefines
