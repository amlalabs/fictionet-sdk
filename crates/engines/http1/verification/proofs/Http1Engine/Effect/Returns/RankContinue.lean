import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Rank
import Http1Engine.Effect.Http1.Drive
import Http1Engine.Effect.Rules.InterimSent
import Http1Engine.Effect.Rules.Oldest

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}

open Http1EngineRules

theorem continue_oldest {r : connection.Rules PENDING} (due : r.owed = ok .Continue) :
    ∃ ex, r.oldest = ok (some ex) := by
  cases (owed_iff ..).mp due with
  | continueDue =>
    rename_i pending start ex row _ _ _
    exact ⟨ex, (oldest_iff ..).mpr (.some pending start ex row rfl)⟩
  | idleEmpty | idleBadStart | error | nothing => contradiction

theorem error_oldest {r : connection.Rules PENDING} (due : r.owed = ok .Error) :
    ∃ ex, r.oldest = ok (some ex) ∧ ex.error.isSome = true := by
  cases (owed_iff ..).mp due with
  | error =>
    rename_i pending start ex row err _
    exact ⟨ex, (oldest_iff ..).mpr (.some pending start ex row rfl), err⟩
  | idleEmpty | idleBadStart | continueDue | nothing => contradiction

private theorem interim_cleared {r r' : connection.Rules PENDING} (due : r.owed = ok .Continue)
    (sent : r.interim_sent 100#u16 false = ok r') : r'.owed ≠ ok .Continue := by
  obtain ⟨ex, get⟩ := continue_oldest due
  have first := rules_owed_continue_facts r ex get due
  have start : r.start.val < PENDING.val := by
    cases (oldest_iff ..).mp get with
    | empty | badStart => contradiction
    | some _ inside _ _ _ => exact Nat.lt_of_not_ge ((UScalar.le_equiv _ _).not.mp inside)
  have pending := first.pend_pos
  have result := interim_sent_ok _ _ _ _ start (by omega) sent
  have changed := result.resolve_left (fun no => no.1 rfl)
  obtain ⟨info, rows, update⟩ := changed.2
  intro again
  obtain ⟨other, read⟩ := continue_oldest again
  have post := rules_owed_continue_facts r' other read again
  have zero := update.rows_eq 0 (by omega)
  rw [post.row0, ite_eq_left rfl] at zero
  have waiting := post.continue_due
  rw [Option.some.inj zero] at waiting
  contradiction

theorem continue_less {ex : connection.Info} (ready : s.write = .Ready)
    (due : s.rules.owed = ok .Continue)
    (run : rules.Http1.continue_now aR aM cB hH kK cC s ex = ok next) : Less next s := by
  obtain ⟨r, sent, core, _⟩ := continue_now_effect aR aM cB hH kK cC _ _ _ run
  refine Less.write core.segment core.carry core.reading (by rw [core.read]) ?_
  simp [writeLeft, core.write, core.rules, ready, due, interim_cleared due sent]

end Http1EngineReturns
