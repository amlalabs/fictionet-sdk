import Http3EngineRefines.Terminal
import Http3EngineRefines.Frame

/-! # DATA payload (`dataChunk`, RFC 9114 sections 4.1, 6.2.1 and 7.2.1)

Both sides of `prepare_live` for `DataChunk`. The spec reads a chunk of
DATA payload on a row the frame reader reads (`FramedSource`) with no
section begun (`DataReady`) as `receiveFrame` of a DATA frame. No row this
engine keeps takes DATA:
- on the peer's control stream DATA is H3_MISSING_SETTINGS before SETTINGS
  and H3_FRAME_UNEXPECTED after (`placementError`);
- a request row's receiving phase is never `body` (it has taken no
  HEADERS), so DATA is H3_FRAME_UNEXPECTED (`messageData`, section 4.1).
Every other case has no spec step: a length past the varint range, a
stream with no row, a row that no longer receives, a row of another kind,
and a request row with a section begun. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize} {c : Http3Engine.Config} {s : Engine ROWS LOWER UPPER}
  {a : Http3Engine.Connection}

/-- DATA on the peer's control stream. -/
theorem data_control {id : Nat} {r : Http3Engine.Stream} (bytes : Http3Engine.Bytes)
    (found : a.streams id = some r) (ho : r.receivingOpen = true) (hk : r.kind = .control) :
    Http3Engine.receiveFrame c a id (.data bytes) false false false =
      Http3Engine.connectionError a (if r.settingsSeen then .frameUnexpected else .missingSettings) := by
  unfold Http3Engine.receiveFrame
  cases hs : r.settingsSeen <;> simp [found, ho, hk, hs, Http3Engine.placementError]

/-- DATA on a request row before its HEADERS. -/
theorem data_request {id : Nat} {r : Http3Engine.Stream} (bytes : Http3Engine.Bytes)
    (found : a.streams id = some r) (ho : r.receivingOpen = true) (hk : r.kind = .request)
    (tunnel : r.tunnel = false) (phase : r.receiving.phase ≠ .body) (idle : r.pending = []) :
    Http3Engine.receiveFrame c a id (.data bytes) false false false =
      Http3Engine.connectionError a .frameUnexpected := by
  unfold Http3Engine.receiveFrame
  simp [found, ho, hk, idle, Http3Engine.placementError, Http3Engine.Frame.sec, Http3Engine.Frame.unknownType,
    Http3Engine.PushReady, Http3Engine.processFrame, Http3Engine.messageData, tunnel, phase]

/-- `CoreStep.dataChunk`: both sides of `prepare_live`. -/
theorem live_data_chunk (h : Rel c s a) (closed : a.closed = false) (w n : U64) (bytes : Http3Engine.Bytes)
    (hlen : bytes.length = n.val)
    (ready : Http3Engine.InputReady c a (.dataChunk w.val bytes)) :
    ∃ o, Http3.prepare_live s (.DataChunk w n) = ok o ∧ Prepared c s a (.dataChunk w.val bytes) o ∧
      ∀ p, o = some p → PreparedTo c s a (.dataChunk w.val bytes) p
        (Http3Engine.receiveFrame c a w.val (.data bytes) false false false) := by
  -- A plan for a connection error that `receiveFrame` gives.
  have named : ∀ (E : fictionet_engine_http3.Error),
      Http3Engine.CoreStep c a (.dataChunk w.val bytes)
        (Http3Engine.receiveFrame c a w.val (.data bytes) false false false) →
      Http3Engine.receiveFrame c a w.val (.data bytes) false false false =
        Http3Engine.connectionError a (error E) →
      ∃ o, (do let p ← Http3.error s E; ok (some p)) = ok o ∧ Prepared c s a (.dataChunk w.val bytes) o ∧
        ∀ p, o = some p → PreparedTo c s a (.dataChunk w.val bytes) p
          (Http3Engine.receiveFrame c a w.val (.data bytes) false false false) := by
    intro E cstep eq
    rw [eq] at cstep
    obtain ⟨p, hp, hto⟩ := error_to h closed ready E cstep
    exact ⟨some p, by rw [hp, bind_ok], hto.prepared, fun _ e => by cases e; rw [eq]; exact hto⟩
  simp only [Http3.prepare_live, Http3.prepare_data_chunk]
  by_cases hbig : n > fictionet_engine_http3.VARINT_MAX
  · refine ⟨none, by simp [hbig], none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
    cases hc with
    | dataChunk _ _ lb _ _ =>
      rw [hlen] at lb
      have h1 := (u64_le _ _).mp ((varint_le n).mpr lb)
      have h2 := (u64_lt _ _).mp hbig
      omega
  have hvar : Http3Engine.VarInt bytes.length := by
    rw [hlen]; exact (varint_le n).mp (by rw [u64_le]; have := (u64_lt _ _).not.mp hbig; omega)
  simp only [hbig, ↓reduceIte]
  obtain ⟨rs, o, hrs, hids, hnd, hst, ho, hm⟩ := find_row h.toCore w
  rw [ho, bind_ok]
  cases o with
  | none =>
    refine ⟨none, rfl, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
    cases hc with
    | dataChunk _ _ _ source _ =>
      obtain ⟨r, hr, _⟩ := source
      rw [hm.1] at hr; cases hr
  | some k =>
    obtain ⟨hk, hw, hs⟩ := hm
    simp only [Http3Rows.get_spec _ s.rows rs hrs k hk, bind_ok]
    cases hro : rs[k.val].2.receiving_open with
    | false =>
      refine ⟨none, by simp, none_of (fun a' hc => ?_) (by simp) (by simp), fun _ e => by cases e⟩
      cases hc with
      | dataChunk _ _ _ source _ =>
        obtain ⟨r, hr, hsrc⟩ := source
        rw [hs] at hr; cases hr
        have hro2 := hsrc.1
        simp [row, hro] at hro2
    | true =>
      have ho' : (row rs[k.val].2).receivingOpen = true := by simp [row, hro]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, is_control_spec, bind_ok]
      -- Every row's pending list is empty unless it is a request row.
      have idleOf : kind rs[k.val].2.kind ≠ .request → (row rs[k.val].2).pending = [] := by
        intro hq
        by_contra hp
        exact hq (h.pendingRows _ _ hs hp).1
      have pushReady : Http3Engine.PushReady a (row rs[k.val].2) := by
        intro p hp
        have hp' : kind rs[k.val].2.kind = .push p := hp
        cases e : rs[k.val].2.kind <;> rw [e] at hp' <;> simp [kind] at hp'
      by_cases hc : kind rs[k.val].2.kind = .control
      · simp only [hc, decide_true, ↓reduceIte]
        have idle := idleOf (by rw [hc]; decide)
        have dready : Http3Engine.DataReady a w.val := fun r hr => by
          rw [hs] at hr; cases hr; exact ⟨idle, pushReady⟩
        have cstep := Http3Engine.CoreStep.dataChunk (c := c) a w.val bytes hvar
          ⟨_, hs, ho', Or.inl hc⟩ dready
        have eq := data_control (c := c) bytes hs ho' hc
        cases hseen : rs[k.val].2.settings_seen with
        | true =>
          have e : (if (row rs[k.val].2).settingsSeen = true then Http3Engine.Error.frameUnexpected
              else .missingSettings) = error .FrameUnexpected := by simp [row, hseen, error]
          rw [e] at eq
          simp only [hseen, ↓reduceIte]
          exact named .FrameUnexpected cstep eq
        | false =>
          have e : (if (row rs[k.val].2).settingsSeen = true then Http3Engine.Error.frameUnexpected
              else .missingSettings) = error .MissingSettings := by simp [row, hseen, error]
          rw [e] at eq
          simpa using named .MissingSettings cstep eq
      · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, is_request_spec, has_pending_spec, bind_ok]
        by_cases hq : kind rs[k.val].2.kind = .request
        · by_cases hp : pendingOf rs[k.val].2.pending ≠ []
          · refine ⟨none, by simp [hq, -pendingOf, hp], none_of (fun a' hc' => ?_) (by simp) (by simp), fun _ e => by cases e⟩
            cases hc' with
            | dataChunk _ _ _ _ dready =>
              exact hp (by simpa [row] using (dready _ hs).1)
          · have idle : (row rs[k.val].2).pending = [] := by simpa [row] using hp
            have dready : Http3Engine.DataReady a w.val := fun r hr => by
              rw [hs] at hr; cases hr; exact ⟨idle, pushReady⟩
            have cstep := Http3Engine.CoreStep.dataChunk (c := c) a w.val bytes hvar
              ⟨_, hs, ho', Or.inr (Or.inl hq)⟩ dready
            have phase : (row rs[k.val].2).receiving.phase ≠ .body := by
              cases hab : rs[k.val].2.receiving_abandoned <;> simp [row, hab]
            have eq := data_request (c := c) bytes hs ho' hq (by simp [row]) phase idle
            simp only [hq, decide_true, ↓reduceIte, Bool.true_and]
            simp only [hp, decide_false, Bool.not_false, ↓reduceIte]
            exact named .FrameUnexpected cstep eq
        · refine ⟨none, by simp [hq], none_of (fun a' hc' => ?_) (by simp) (by simp), fun _ e => by cases e⟩
          cases hc' with
          | dataChunk _ _ _ source _ =>
            obtain ⟨r, hr, _, hkind⟩ := source
            rw [hs] at hr; cases hr
            rcases hkind with e | e | ⟨p, e⟩
            · exact hc e
            · exact hq e
            · cases ek : rs[k.val].2.kind <;> simp [row, kind, ek] at e

#print axioms live_data_chunk

end Http3EngineRefines
