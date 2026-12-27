module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_room
@[expose] public section

/-! # Effect lemma for `rules.Http1.room` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (Ok ok_eq_ok usub_ok queue_len_eq)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact run relation of `rules.Http1.room`. -/
inductive RoomRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (user wire : Usize) (b : Bool) : Prop where
  | userOver (hu : s.user.len > USER) (hb : b = false)
  | wireOver (hu : ¬ s.user.len > USER) (hw : s.wire.len > WIRE) (hb : b = false)
  | userShort (hu : ¬ s.user.len > USER) (hw : ¬ s.wire.len > WIRE)
      (i : Usize) (hi : USER - s.user.len = ok i) (hshort : ¬ i ≥ user) (hb : b = false)
  | checked (hu : ¬ s.user.len > USER) (hw : ¬ s.wire.len > WIRE)
      (i : Usize) (hi : USER - s.user.len = ok i) (hge : i ≥ user)
      (i1 : Usize) (hi1 : WIRE - s.wire.len = ok i1) (hb : b = decide (i1 ≥ wire))

/-- Two-way effect lemma for `rules.Http1.room`. -/
theorem room_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (user wire : Usize) (b : Bool) :
    rules.Http1.room aR aM cB hH kK cC s user wire = ok b ↔ RoomRun s user wire b := by
  unfold rules.Http1.room
  rw [queue_len_eq, queue_len_eq]
  simp only [bind_ok]
  constructor
  · intro h
    split at h
    · exact .userOver ‹_› (ok_eq_ok.mp h).symm
    · split at h
      · exact .wireOver ‹_› ‹_› (ok_eq_ok.mp h).symm
      · ok_simp h
        obtain ⟨i, hi, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨i1, hi1, hb⟩ := h
          exact .checked ‹_› ‹_› i hi ‹_› i1 hi1 hb.symm
        · exact .userShort ‹_› ‹_› i hi ‹_› (ok_eq_ok.mp h).symm
  · intro h
    cases h with
    | userOver hu hb => simp [hu, hb]
    | wireOver hu hw hb => simp [hu, hw, hb]
    | userShort hu hw i hi hshort hb =>
      simp only [hu, hw, ↓reduceIte]; rw [hi]; simp only [bind_ok, hshort, ↓reduceIte, hb]
    | checked hu hw i hi hge i1 hi1 hb =>
      simp only [hu, hw, ↓reduceIte]; rw [hi]; simp only [bind_ok, hge, ↓reduceIte]; rw [hi1]; simp [hb]

/-- `room` says yes only when the application queue has `user` free places. -/
theorem room_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (user wire : Usize) :
    Ok (rules.Http1.room aR aM cB hH kK cC s user wire) fun b =>
      b = true → s.user.len.val + user.val ≤ USER.val := by
  intro b h hbt
  cases (room_iff aR aM cB hH kK cC s user wire b).mp h with
  | userOver _ hb | wireOver _ _ hb | userShort _ _ _ _ _ hb => rw [hbt] at hb; cases hb
  | checked _ _ i hi hge _ _ _ =>
    obtain ⟨hle, hiv⟩ := usub_ok hi
    have := (UScalar.le_equiv _ _).mp hge
    omega

end Http1EngineRuns
