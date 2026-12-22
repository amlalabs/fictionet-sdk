module
public import Http1Engine.Effect.Http1.Room
public import Http1Engine.Effect.Rules.Pending
import all FictionetEngineHttp1.Groups.connection_Rules_impl_pending
import all FictionetEngineHttp1.Groups.rules_HEAD_EVENTS
@[expose] public section

/-! # Effect lemma for `rules.Http1.read_room` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Event budget computed by `rules.Http1.read_room`. -/
def readRoomEvents (ends : Usize) : Usize :=
  if ends > rules.HEAD_EVENTS then ends else rules.HEAD_EVENTS

/-- Exact run relation of `rules.Http1.read_room`. -/
inductive ReadRoomRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) : Prop where
  | parked (hp : s.parked ≠ 0#usize) (hb : b = false)
  | checked (hp : s.parked = 0#usize) (ends : Usize) (hends : s.rules.pending + 2#usize = ok ends)
      (hroom : rules.Http1.room aR aM cB hH kK cC s (readRoomEvents ends) rules.READ_WRITES = ok b)

/-- Two-way effect lemma for `rules.Http1.read_room`. -/
theorem read_room_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool) :
    rules.Http1.read_room aR aM cB hH kK cC s = ok b ↔
      ReadRoomRun aR aM cB hH kK cC s b := by
  have hev : ∀ ends : Usize,
      (if ends > rules.HEAD_EVENTS then ok ends else ok rules.HEAD_EVENTS) =
        ok (readRoomEvents ends) := by
    intro ends; unfold readRoomEvents; split <;> rfl
  unfold rules.Http1.read_room
  constructor
  · intro h
    split at h
    · rename_i hp; exact .parked (by simpa using hp) (ok_eq_ok.mp h).symm
    · rename_i hp
      have hp' : s.parked = 0#usize := UScalar.eq_of_val_eq (by simpa using hp)
      simp only [Http1EngineRules.rules_pending_eq, bind_ok] at h
      ok_simp h
      obtain ⟨ends, hends, h⟩ := h
      rw [hev] at h
      obtain ⟨a, ha, h⟩ := h
      rw [ok_eq_ok] at ha; subst ha
      exact .checked hp' ends hends h
  · intro h
    cases h with
    | parked hp hb => simp [hp, hb]
    | checked hp ends hends hroom =>
      simp only [hp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Http1EngineRules.rules_pending_eq, bind_ok]
      rw [hends]; simp only [bind_ok, hev, hroom]

theorem read_room_spec (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.read_room aR aM cB hH kK cC s = ok true) :
    s.user.len.val + 6 ≤ USER.val := by
  cases (read_room_iff aR aM cB hH kK cC s true).mp h with
  | parked _ hb => cases hb
  | checked _ ends _ hroom =>
    have hr := room_spec aR aM cB hH kK cC s _ rules.READ_WRITES true hroom rfl
    have hev6 : 6 ≤ (readRoomEvents ends).val := by
      unfold readRoomEvents
      split
      · rename_i hgt; simp [gt_iff_lt, UScalar.lt_equiv, rules.HEAD_EVENTS] at hgt; omega
      · simp [rules.HEAD_EVENTS]
    omega

end Http1EngineRuns
