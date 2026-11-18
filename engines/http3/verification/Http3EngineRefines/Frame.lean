import Http3EngineRefines.FrameDecode
import Http3EngineRefines.Terminal

/-! # A frame on a framed stream

Both sides of `prepare_live` for `frame` (`CoreStep.frame`, `receiveFrame`),
for the frames that carry no field section and no content: SETTINGS,
GOAWAY, MAX_PUSH_ID, CANCEL_PUSH and frames of unknown or HTTP/2-reserved
type (RFC 9114 sections 6.2.1, 7.2.3, 7.2.4, 7.2.6, 7.2.7, 7.2.8).

On the peer's control stream SETTINGS comes first and once
(H3_MISSING_SETTINGS, H3_FRAME_UNEXPECTED); reserved or rejected repeated
settings are H3_SETTINGS_ERROR; a remembered table capacity cannot change
(H3_QPACK_DECODER_STREAM_ERROR) and an accepted early-data client needs
compatible settings. GOAWAY bounds never grow and a client's is a request
stream (H3_ID_ERROR); no row this engine keeps is one GOAWAY cancels.
MAX_PUSH_ID is a client's frame and never shrinks. CANCEL_PUSH names no
push this engine allows (H3_ID_ERROR). On a request stream only an unknown
frame type is allowed. A frame on a stream that is not framed, or not
receiving, has no step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-! ## The Rust helpers -/

theorem reserved_frame_spec (k : U64) :
    fictionet_engine_http3.reserved_frame k = ok (Http3Spec.isReservedH2FrameType k.val) := by
  simp [fictionet_engine_http3.reserved_frame, Http3Spec.isReservedH2FrameType, u64_eq]
  rw [Bool.eq_iff_iff]; simp

theorem defined_frame_spec (k : U64) :
    fictionet_engine_http3.defined_frame k = ok (Http3Spec.isDefinedFrameType k.val) := by
  simp [fictionet_engine_http3.defined_frame, Http3Spec.isDefinedFrameType, Http3Spec.FrameType.data,
    Http3Spec.FrameType.headers, Http3Spec.FrameType.cancelPush, Http3Spec.FrameType.settings,
    Http3Spec.FrameType.pushPromise, Http3Spec.FrameType.goaway, Http3Spec.FrameType.maxPushId, u64_eq]
  rw [Bool.eq_iff_iff]; simp

theorem unknown_type_spec (k : U64) (hk : Http3Engine.VarInt k.val) :
    ∃ b, fictionet_engine_http3.unknown_type k = ok b ∧ (b = true ↔ Http3Engine.UnknownFrame k.val) := by
  simp only [fictionet_engine_http3.unknown_type, reserved_frame_spec, defined_frame_spec, bind_ok,
    Http3Engine.UnknownFrame]
  refine ⟨_, rfl, ?_⟩
  cases Http3Spec.isDefinedFrameType k.val <;> cases Http3Spec.isReservedH2FrameType k.val <;> simp [hk]

theorem frame_fits_rel {f : fictionet_engine_http3.PeerFrame} {v : Http3Engine.Frame} (hf : FrameRel f v) :
    fictionet_engine_http3.frame_fits f = ok true := by
  cases f with
  | Settings _ => rfl
  | Goaway n => obtain ⟨_, hn⟩ := hf; simp [fictionet_engine_http3.frame_fits, (varint_le n).mpr hn]
  | MaxPushId n => obtain ⟨_, hn⟩ := hf; simp [fictionet_engine_http3.frame_fits, (varint_le n).mpr hn]
  | CancelPush n => obtain ⟨_, hn⟩ := hf; simp [fictionet_engine_http3.frame_fits, (varint_le n).mpr hn]
  | Unknown kind length =>
    obtain ⟨_, _, _, hk, hl, hd⟩ := hf
    simp only [fictionet_engine_http3.frame_fits, reserved_frame_spec, defined_frame_spec, bind_ok,
      (varint_le kind).mpr hk, (varint_le length).mpr hl]
    rcases hd with hd | hd <;> simp [hd]

theorem early_compatible_spec (old fresh : fictionet_engine_http3.PeerSettings) :
    ∃ b, fictionet_engine_http3.early_compatible old fresh = ok b ∧
      (b = true ↔ Http3Engine.EarlyCompatible (settings old) (settings fresh)) := by
  obtain ⟨of, ot, ob⟩ := old
  obtain ⟨ff, ft, fb⟩ := fresh
  unfold fictionet_engine_http3.early_compatible Http3Engine.EarlyCompatible
  cases of <;> cases ff <;> simp [settings, u64_le, u64_eq] <;> omega

/-! ## The spec side -/

/-- Every row is an engine row. -/
theorem stream_row (h : Core c s a) {id : Nat} {r : Http3Engine.Stream} (hs : a.streams id = some r) :
    ∃ v, r = row v := by
  obtain ⟨rs, _, _, _, hst⟩ := h.rowsHeld
  rw [hst] at hs
  obtain ⟨v, hv, _⟩ := lookup_some hs
  exact ⟨v, hv⟩

theorem kind_no_push (k : fictionet_engine_http3.Kind) (p : Nat) : kind k ≠ .push p := by
  cases k <;> simp [kind]

/-- `receiveFrame` of a frame with no field section on a receiving control
or request row: placement, then `processFrame`. -/
theorem receive_eq {id : Nat} {r : Http3Engine.Stream} {v : Http3Engine.Frame} (d x rp : Bool)
    (found : a.streams id = some r) (ho : r.receivingOpen = true)
    (hk : r.kind = .control ∨ r.kind = .request) (hsec : v.sec = none)
    (hcl : Http3Engine.placementError c a r v = none → r.kind = .control ∨ v.unknownType = true) :
    Http3Engine.receiveFrame c a id v d x rp =
      match Http3Engine.placementError c a r v with
      | some e => Http3Engine.connectionError a e
      | none => Http3Engine.processFrame c a id r v d x rp := by
  have hig : r.kind ≠ .ignored := by rcases hk with h | h <;> rw [h] <;> decide
  unfold Http3Engine.receiveFrame
  cases hp : Http3Engine.placementError c a r v with
  | some e => simp [found, ho, hig, hp]
  | none =>
    rcases hcl hp with hc | hu
    · simp [found, ho, hig, hp, hsec, hc]
    · simp [found, ho, hig, hp, hsec, hu]

theorem fold_fixed {α β : Type} (f : β → α → β) (t : β) (hf : ∀ x, f t x = t) (l : List α) :
    l.foldl f t = t := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp only [List.foldl_cons, hf, ih]

/-- GOAWAY cancels no row this engine keeps: a client keeps no request
rows, and no row is a push stream. -/
theorem goaway_fold (h : Core c s a) (n : Nat) :
    a.streamIds.foldl (fun next sid => Http3Engine.goawayStream c next n sid) { a with peerGoaway := some n } =
      { a with peerGoaway := some n } := by
  have key : ∀ sid, Http3Engine.goawayStream c { a with peerGoaway := some n } n sid =
      { a with peerGoaway := some n } := by
    intro sid
    unfold Http3Engine.goawayStream
    cases hs : a.streams sid with
    | none => simp [hs]
    | some r =>
      obtain ⟨v, rfl⟩ := stream_row h hs
      simp only [hs]
      cases hk : kind v.kind with
      | request =>
        have := h.clientRequests sid _ hs (by simpa [row] using hk)
        simp [row, hk, this]
      | push p => exact absurd hk (kind_no_push _ _)
      | _ => simp [row, hk]
  exact fold_fixed _ _ key a.streamIds

theorem is_control_spec (k : fictionet_engine_http3.Kind) :
    fictionet_engine_http3.is_control k = ok (decide (kind k = .control)) := by
  cases k <;> rfl

theorem frame_sec {f : fictionet_engine_http3.PeerFrame} {v : Http3Engine.Frame} (hf : FrameRel f v) :
    v.sec = none := by
  cases f <;> simp only [FrameRel] at hf
  · obtain ⟨ss, rfl, _⟩ := hf; rfl
  all_goals first | (obtain ⟨rfl, _⟩ := hf; rfl) | (obtain ⟨_, _, rfl, _⟩ := hf; rfl)

theorem frame_ready {w : Nat} {f : fictionet_engine_http3.PeerFrame} {v : Http3Engine.Frame}
    (hf : FrameRel f v) : Http3Engine.FrameReady a w v := by
  cases f <;> simp only [FrameRel] at hf
  · obtain ⟨ss, rfl, _⟩ := hf; trivial
  all_goals first | (obtain ⟨rfl, _⟩ := hf; trivial) | (obtain ⟨_, _, rfl, _⟩ := hf; trivial)

/-- No frame step on a stream that is not framed. -/
theorem frame_none {w : Nat} {v : Http3Engine.Frame} {d x rp : Bool}
    (hn : ∀ r, a.streams w = some r → ¬ Http3Engine.FramedSource r) :
    Prepared c s a (.frame w v d x rp) none :=
  none_of (fun a' hc => by cases hc with | frame _ _ _ row _ _ _ found source => exact hn row found source)
    (by simp) (by simp)

/-- The step on a frame the engine names, on a framed stream. -/
theorem frame_step {w : Nat} {r : Http3Engine.Stream} {f : fictionet_engine_http3.PeerFrame}
    {v : Http3Engine.Frame} (d x rp : Bool) (hf : FrameRel f v) (found : a.streams w = some r)
    (source : Http3Engine.FramedSource r) :
    Http3Engine.CoreStep c a (.frame w v d x rp) (Http3Engine.receiveFrame c a w v d x rp) := by
  obtain ⟨raw, tb, lb, dec⟩ := frame_raw c a r hf
  exact frame_core d x rp found source raw tb lb dec (frame_ready hf)

/-- On the control stream a frame is `controlFrame`: the placement checks
give the same errors. -/
theorem receive_control {w : Nat} {r : Http3Engine.Stream} {f : fictionet_engine_http3.PeerFrame}
    {v : Http3Engine.Frame} (d x rp : Bool) (hf : FrameRel f v) (found : a.streams w = some r)
    (ho : r.receivingOpen = true) (hk : r.kind = .control) :
    Http3Engine.receiveFrame c a w v d x rp = Http3Engine.controlFrame c a w r v d := by
  rw [receive_eq d x rp found ho (Or.inl hk) (frame_sec hf) (fun _ => Or.inl hk)]
  cases f <;> simp only [FrameRel] at hf
  · obtain ⟨ss, rfl, _⟩ := hf
    cases hs : r.settingsSeen <;>
      simp [Http3Engine.placementError, Http3Engine.processFrame, Http3Engine.controlFrame, hk, hs]
  all_goals first
    | (obtain ⟨rfl, _⟩ := hf
       cases hs : r.settingsSeen <;>
         simp [Http3Engine.placementError, Http3Engine.processFrame, Http3Engine.controlFrame, hk, hs])
    | (rename_i kind length
       obtain ⟨bytes, _, rfl, _⟩ := hf
       cases hs : r.settingsSeen <;>
         by_cases hu : Http3Engine.UnknownFrame kind.val <;>
         simp [Http3Engine.placementError, Http3Engine.processFrame, Http3Engine.controlFrame, hk, hs, hu])

open Classical in
/-- On a request stream only an unknown frame type is allowed. -/
theorem receive_request {w : Nat} {r : Http3Engine.Stream} {f : fictionet_engine_http3.PeerFrame}
    {v : Http3Engine.Frame} (d x rp : Bool) (hf : FrameRel f v) (found : a.streams w = some r)
    (ho : r.receivingOpen = true) (hk : r.kind = .request) :
    Http3Engine.receiveFrame c a w v d x rp =
      match v with
      | .unknown kind bytes =>
        if Http3Engine.UnknownFrame kind then Http3Engine.receiveUnknown c a bytes.length
        else Http3Engine.connectionError a .frameUnexpected
      | _ => Http3Engine.connectionError a .frameUnexpected := by
  cases f <;> simp only [FrameRel] at hf
  · obtain ⟨ss, rfl, _⟩ := hf
    rw [receive_eq d x rp found ho (Or.inr hk) rfl (fun hp => by simp [Http3Engine.placementError, hk] at hp)]
    simp [Http3Engine.placementError, hk]
  all_goals first
    | (obtain ⟨rfl, _⟩ := hf
       rw [receive_eq d x rp found ho (Or.inr hk) rfl (fun hp => by simp [Http3Engine.placementError, hk] at hp)]
       simp [Http3Engine.placementError, hk])
    | (rename_i kind length
       obtain ⟨bytes, _, rfl, _⟩ := hf
       rw [receive_eq d x rp found ho (Or.inr hk) rfl (fun _ => Or.inr rfl)]
       by_cases hu : Http3Engine.UnknownFrame kind.val <;>
         simp [Http3Engine.placementError, Http3Engine.processFrame, hk, hu])

end Http3EngineRefines

