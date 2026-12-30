import Http1Engine.Effect.Timeout.Writes

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (Pushed bind_eq_ok)
open fictionet_core (Time)
open Http1Timeout

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE
local notation "driver" => native (HEAD := HEAD) (LINES := LINES) (PENDING := PENDING)
  (USER := USER) (WIRE := WIRE) aR aM cB hH kK cC

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

private theorem content_written {bytes length before}
    (h : SendDataSent aR aM cB hH kK cC s next bytes length before)
    (free : s.wire.len.val + 6 ≤ WIRE.val) :
    occupied s < occupied next ∧ next.now = s.now ∧ next.last_activity = s.now ∧
      next.wire.len.val < WIRE.val := by
  have pre : occupied s ≤ occupied h.s1 ∧ h.s1.now = s.now ∧
      h.s1.wire.len.val ≤ s.wire.len.val + 1 := by
    have first := h.hs1
    split at first
    · obtain ⟨_, _, send⟩ := bind_eq_ok.mp first
      grind only [→ wrote, occupied]
    · grind only [occupied, ok.injEq]
  have body := wrote aR aM cB hH kK cC h.hs2 (by omega)
  have active := h.hact
  have suffix := h.hs3
  unfold sendDataSuffix at suffix
  split at suffix
  · split at suffix
    · obtain ⟨_, _, send⟩ := bind_eq_ok.mp suffix
      grind only [→ wrote, occupied, active_eq, ok.injEq]
    · grind only [occupied, active_eq, ok.injEq]
  · grind only [occupied, active_eq, ok.injEq]

theorem content_mark {bytes done} (free : s.wire.len.val + 6 ≤ WIRE.val)
    (call : rules.Http1.send_data aR aM cB hH kK cC s bytes = ok (done,next)) :
    CommandMark s next := by
  cases (send_data_iff ..).mp call
  case noneSent h _ | someKeep h _ | someFinish h _ _ _ _ _ =>
    have written := content_written aR aM cB hH kK cC h free
    grind only [CommandMark, → finish_mark, occupied]
  all_goals grind only [CommandMark, occupied]

end Http1Timeout
