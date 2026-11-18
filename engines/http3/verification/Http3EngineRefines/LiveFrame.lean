import Http3EngineRefines.Settings

/-! # Both sides of `prepare_live` for every frame the Rust names

`live_frame`: a frame on a stream with no row, a row that no longer
receives, or a row that is neither a control nor a request stream has no
spec step (`frame_none`). On the peer's control stream, SETTINGS comes
first and once (`settings_prepared`, H3_FRAME_UNEXPECTED on a second),
every other frame before SETTINGS is H3_MISSING_SETTINGS, and after it
GOAWAY, MAX_PUSH_ID and unknown frames are `FrameStep.lean`'s; CANCEL_PUSH
names no push this engine allows (H3_ID_ERROR, RFC 9114 section 7.2.3). On a
request stream only an unknown frame type is allowed (sections 4.1 and 7.2).

For a Rust frame no spec frame is, `prepare_live` gives no transition
(`frame_unfit_none`) and `handle` refuses it with the state unchanged
(`handle_unfit`); `handle_frame` in `Handle.lean` is the case split over
every Rust `Frame` event. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- Before SETTINGS, every other frame on the control stream is
H3_MISSING_SETTINGS. -/
theorem control_missing {w : Nat} {r : Http3Engine.Stream} {v : Http3Engine.Frame} {d : Bool}
    (seen : r.settingsSeen = false) (hv : ∀ ss, v ≠ .settings ss) :
    Http3Engine.controlFrame c a w r v d = Http3Engine.connectionError a (error .MissingSettings) := by
  cases v with
  | settings ss => exact absurd rfl (hv ss)
  | _ => unfold Http3Engine.controlFrame; simp [seen, error]

/-- CANCEL_PUSH after SETTINGS: this engine sends no MAX_PUSH_ID and
promises no push, so every push ID is H3_ID_ERROR. -/
theorem control_cancel_push (h : Core c s a) {w : Nat} {r : Http3Engine.Stream} {push d : _}
    (seen : r.settingsSeen = true) :
    Http3Engine.controlFrame c a w r (.cancelPush push) d = Http3Engine.connectionError a (error .Id) := by
  have hc := h.unfilled.pushCount
  have hs := h.unfilled.sentMaximumPush
  unfold Http3Engine.controlFrame
  simp only [seen, hc, hs]
  by_cases server : c.role = .server
  · simp only [server, ↓reduceIte, error]
    split_ifs <;> simp_all
  · simp only [server, ↓reduceIte, error]
    split_ifs <;> simp_all

theorem frame_none_row {w : Nat} {v : Http3Engine.Frame} {d x rp : Bool} {rv : fictionet_engine_http3.Row}
    (hs : a.streams w = some (row rv)) (hn : ¬ Http3Engine.FramedSource (row rv)) :
    Prepared c s a (.frame w v d x rp) none :=
  frame_none (fun r hr => by rw [hs] at hr; cases hr; exact hn)

/-- Both sides of `prepare_live` for a frame the Rust names. Every plan it
prepares steps to the spec's `receiveFrame`. -/
theorem live_frame (h : Rel c s a) (closed : a.closed = false) (w : U64)
    (f : fictionet_engine_http3.PeerFrame) (d : Bool) {v : Http3Engine.Frame} {x rp : Bool}
    (hf : FrameRel f v) (ready : Http3Engine.InputReady c a (.frame w.val v d x rp)) :
    ∃ o, Http3.prepare_live s (.Frame w f d) = ok o ∧ Prepared c s a (.frame w.val v d x rp) o ∧
      ∀ p, o = some p →
        PreparedTo c s a (.frame w.val v d x rp) p (Http3Engine.receiveFrame c a w.val v d x rp) := by
  have lift : ∀ (q : Result (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge)),
      (∃ p, q = ok p ∧
        PreparedTo c s a (.frame w.val v d x rp) p (Http3Engine.receiveFrame c a w.val v d x rp)) →
      ∃ o, (do let p ← q; ok (some p)) = ok o ∧ Prepared c s a (.frame w.val v d x rp) o ∧
        ∀ p, o = some p →
          PreparedTo c s a (.frame w.val v d x rp) p (Http3Engine.receiveFrame c a w.val v d x rp) := by
    rintro q ⟨p, rfl, hp⟩
    exact ⟨some p, by simp only [bind_ok], hp.prepared, fun _ e => by cases e; exact hp⟩
  have none_ : Prepared c s a (.frame w.val v d x rp) none →
      ∃ o, (ok none : Result (Option (fictionet_engine_http3.Transition × fictionet_engine_http3.Charge))) = ok o ∧
        Prepared c s a (.frame w.val v d x rp) o ∧ ∀ p, o = some p →
          PreparedTo c s a (.frame w.val v d x rp) p (Http3Engine.receiveFrame c a w.val v d x rp) :=
    fun hn => ⟨none, rfl, hn, fun _ e => by cases e⟩
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  simp only [Http3.prepare_live, Http3.prepare_frame, ho, bind_ok]
  cases o with
  | none => exact none_ (frame_none (fun r hr => by rw [hm.1] at hr; cases hr))
  | some k =>
  obtain ⟨hk, hw, hs⟩ := hm
  simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, frame_fits_rel hf, bind_ok, Bool.and_true]
  cases hro : rs[k.val].2.receiving_open with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine none_ (frame_none_row hs fun src => ?_)
    have := src.1
    simp [row, hro] at this
  | true =>
  have ho' : (row rs[k.val].2).receivingOpen = true := by simp [row, hro]
  simp only [↓reduceIte, is_control_spec, bind_ok]
  have hw' : rs[k.val].1.val = w.val := by rw [hw]
  by_cases hc : kind rs[k.val].2.kind = .control
  · simp only [hc, decide_true, ↓reduceIte]
    have hctl : rs[k.val].2.kind = .Control := by
      cases e : rs[k.val].2.kind <;> simp_all [kind]
    have source : Http3Engine.FramedSource (row rs[k.val].2) := ⟨ho', Or.inl hc⟩
    have he := receive_control (c := c) d x rp hf hs ho' hc
    have err : ∀ E, Http3Engine.controlFrame c a w.val (row rs[k.val].2) v d =
        Http3Engine.connectionError a (error E) →
        ∃ p, Http3.error s E = ok p ∧
          PreparedTo c s a (.frame w.val v d x rp) p (Http3Engine.receiveFrame c a w.val v d x rp) :=
      fun E e => frame_error h closed ready hf hs source E (he.trans e)
    apply lift
    unfold Http3.control_frame
    cases hseen : rs[k.val].2.settings_seen with
    | false =>
      have seen : (row rs[k.val].2).settingsSeen = false := by simp [row, hseen]
      cases f with
      | Settings sf =>
        exact settings_prepared h closed ready hf hs source he rs hrs hnd hids hst k hk hw' rfl hctl seen
      | Goaway b =>
        obtain ⟨rfl, _⟩ := id hf
        exact err _ (control_missing seen (by simp))
      | MaxPushId n =>
        obtain ⟨rfl, _⟩ := id hf
        exact err _ (control_missing seen (by simp))
      | CancelPush n =>
        obtain ⟨rfl, _⟩ := id hf
        exact err _ (control_missing seen (by simp))
      | Unknown kind length =>
        obtain ⟨bytes, _, rfl, _⟩ := id hf
        exact err _ (control_missing seen (by simp))
    | true =>
      have seen : (row rs[k.val].2).settingsSeen = true := by simp [row, hseen]
      cases f with
      | Settings sf =>
        obtain ⟨ss, rfl, _⟩ := id hf
        refine err _ ?_
        unfold Http3Engine.controlFrame
        simp [seen, error]
      | Goaway b => exact goaway_prepared h closed ready hf hs source he seen
      | MaxPushId n => exact max_push_prepared h closed ready hf hs source he seen
      | CancelPush n =>
        obtain ⟨rfl, _⟩ := id hf
        exact err _ (control_cancel_push h.toCore seen)
      | Unknown kind length =>
        refine unknown_prepared h closed ready hf hs source fun bytes hb => ?_
        subst hb
        rw [he]
        unfold Http3Engine.controlFrame
        simp [seen]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, is_request_spec, bind_ok]
    by_cases hq : kind rs[k.val].2.kind = .request
    · simp only [hq, decide_true, ↓reduceIte]
      have source : Http3Engine.FramedSource (row rs[k.val].2) := ⟨ho', Or.inr (Or.inl hq)⟩
      have he := receive_request (c := c) d x rp hf hs ho' hq
      have err : ∀ E, Http3Engine.receiveFrame c a w.val v d x rp = Http3Engine.connectionError a (error E) →
          ∃ p, Http3.error s E = ok p ∧
            PreparedTo c s a (.frame w.val v d x rp) p (Http3Engine.receiveFrame c a w.val v d x rp) :=
        fun E e => frame_error h closed ready hf hs source E e
      apply lift
      unfold Http3.request_frame
      cases f with
      | Unknown kind length =>
        exact unknown_prepared h closed ready hf hs source fun bytes hb => by
          subst hb; rw [he]
      | Settings sf =>
        obtain ⟨ss, rfl, _⟩ := id hf
        exact err _ (by rw [he]; rfl)
      | Goaway b =>
        obtain ⟨rfl, _⟩ := id hf
        exact err _ (by rw [he]; rfl)
      | MaxPushId n =>
        obtain ⟨rfl, _⟩ := id hf
        exact err _ (by rw [he]; rfl)
      | CancelPush n =>
        obtain ⟨rfl, _⟩ := id hf
        exact err _ (by rw [he]; rfl)
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine none_ (frame_none_row hs fun src => ?_)
      rcases src.2 with h1 | h1 | ⟨p, h1⟩
      · exact hc (by simpa [row] using h1)
      · exact hq (by simpa [row] using h1)
      · exact kind_no_push _ p (by simpa [row] using h1)

end Http3EngineRefines
