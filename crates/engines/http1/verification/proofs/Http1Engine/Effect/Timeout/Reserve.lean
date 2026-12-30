import Http1Engine.DeliverySpace
import Http1Engine.Effect.Timeout.Commands
import Http1Engine.Effect.Timeout.Effects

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

/-- Count only effects that leave HTTP live. After closure there is no
further idle stop to reserve. -/
def Cost (s next : Engine) (events writes : Nat) : Prop :=
  next.connection.live = true → s.connection.live = true ∧
    next.user.len.val ≤ s.user.len.val + events ∧ next.wire.len.val ≤ s.wire.len.val + writes

/-- While ready to answer, leave a third place for an automatic
response, even if an incomplete body must be reported first. -/
def Margin (s : Engine) : Prop :=
  s.user.len.val + (match s.read with | .Body _ => 3 | _ => 2) +
    (match s.write with | .Body w => w.waiting.isSome.toNat | .Ready => 1 | .Ended => 0) ≤ USER.val ∧
  s.wire.len.val + (match s.write with | .Ended => 1 | _ => 2) ≤ WIRE.val

theorem Margin.reserve (h : Margin s) : Reserve s := by
  cases r : s.read <;> cases w : s.write <;> simp only [Margin, Reserve, w, r] at h ⊢ <;> omega

def Safe (s : Engine) := s.connection.live = true → Margin s

def ReadSpace (s : Engine) := s.user.len.val + 6 ≤ USER.val ∧ s.wire.len.val + 2 ≤ WIRE.val

theorem plenty (users : s.user.len.val + 4 ≤ USER.val) (writes : s.wire.len.val + 2 ≤ WIRE.val) :
    Margin s := by
  cases r : s.read <;> cases w : s.write <;> simp only [Margin, r, w] <;>
    first | omega | rename_i body; cases body.waiting <;> simp <;> omega

theorem Cost.safe (h : Cost s next 2 0) (room : ReadSpace s) : Safe next := by
  intro live
  have := h live
  unfold ReadSpace at room
  exact plenty (by omega) (by omega)

theorem send_cost {w} (send : rules.Http1.send aR aM cB hH kK cC s w = ok next) :
    next.user = s.user ∧ next.connection = s.connection ∧
      next.write = s.write ∧ next.wire.len.val ≤ s.wire.len.val + 1 := by
  have len : next.wire.len.val ≤ s.wire.len.val + 1 := by
    cases (send_iff ..).mp send with
    | front _ _ eq => subst next; exact Nat.le_succ _
    | queued _ _ _ _ push eq | overrun _ _ _ _ _ push eq =>
      subst next
      refine (Http1EngineLengthBody.push_ok _ _ _ push).elim (fun full => ?_) (fun sent => ?_)
      · have same := full.2.2; dsimp only at same ⊢; rw [same]; exact Nat.le_succ _
      · exact le_of_eq sent.2.2.len
  obtain ⟨same, user⟩ := send_core aR aM cB hH kK cC _ _ _ send
  exact And.intro user ⟨same.connection, same.write, len⟩

theorem emit_cost {ev} (run : rules.Http1.emit aR aM cB hH kK cC s ev = ok next) :
    next.user.len.val ≤ s.user.len.val + 1 ∧ next.wire = s.wire ∧
      next.connection = s.connection ∧ next.write = s.write := by
  have f := emit_frame aR aM cB hH kK cC run
  refine And.intro ?_ ⟨f.wire, f.connection, f.write⟩
  rcases (emit_core aR aM cB hH kK cC _ _ _ run).2 with ⟨_, sent⟩ | ⟨_, sent⟩ <;>
    simp [sent.len]

theorem finish_live {waited} (finish : rules.Http1.finish_closure aR aM cB hH kK cC s waited = ok next) :
    next.connection.live = true → next = s := by
  cases (finish_closure_iff ..).mp finish <;> grind only [→ closed]

theorem half_cost (half : rules.Http1.half_close aR aM cB hH kK cC s = ok next) :
    next.write = .Ended ∧ next.connection = s.connection ∧ next.user = s.user ∧
      next.wire.len.val ≤ s.wire.len.val + 1 := by
  cases (half_close_iff ..).mp half <;> grind only [→ send_cost]

theorem stop_cost (stop : rules.Http1.stop aR aM cB hH kK cC s = ok next) :
    Cost s next 1 1 := by
  obtain ⟨h⟩ := stop_effect aR aM cB hH kK cC _ _ stop
  intro live
  have eq := finish_live aR aM cB hH kK cC h.finish_closure live
  have half := half_cost aR aM cB hH kK cC h.half_close
  cases (abandon_response_iff ..).mp h.abandon <;> grind only [→ emit_cost]

end Http1Timeout
