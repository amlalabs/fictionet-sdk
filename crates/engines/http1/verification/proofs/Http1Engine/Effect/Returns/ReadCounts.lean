import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.RunPublic
import Http1Engine.Effect.Returns.FinishReceive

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
open Http1EnginePorts Http1EngineRules

def RequestRoom (s : Engine) : Prop :=
  s.server = true → s.rules.stop_requests = false →
    s.rules.errors.val < Usize.max ∧ s.rules.last.val < Usize.max

private theorem counters {ch log} {r : connection.Rules PENDING}
    (valid : Live ch r log) (small : r.pending.val < Usize.max) :
    r.errors.val < Usize.max ∧ r.last.val < Usize.max := by
  have fits (f : Nat → Bool) : cnt r.pending.val f < Usize.max := by
    have le := List.length_filter_le f (List.range r.pending.val)
    simp only [List.length_range] at le
    exact lt_of_le_of_lt le small
  rw [valid.errors', valid.last']
  exact ⟨fits _, fits _⟩

theorem Underway.counts {did} (path : Underway aR aM cB hH kK cC s did)
    (live : s.connection.live = true) : RequestRoom s ∧ BodyRoom s := by
  have safe := path.safe.right.left
  have capacity := path.safe.right.right
  have pending := safe.left.right
  have small : s.rules.pending.val < Usize.max := by scalar_tac
  cases path.invariant with
  | client client =>
    have side := client.is_client
    simp [RequestRoom, BodyRoom, side]
  | server server =>
    have inv := server.rules_inv
    constructor
    · intro _ reading
      have active : s.rules.stop_processing = false := by
        cases off : s.rules.stop_processing
        · rfl
        · rw [inv.procReq off] at reading
          contradiction
      exact counters (inv.opened active).2.2 small
    · intro rd body _
      have active := (server.body_ok rd live body).open_proc
      exact ⟨safe.1, (counters (inv.opened active).2.2 small).1⟩

theorem readable_free (read : rules.Http1.readable aR aM cB hH kK cC s = ok true) :
    s.parked = 0#usize := by
  have space : rules.Http1.read_room aR aM cB hH kK cC s = ok true := by
    cases (readable_iff ..).mp read <;> first | assumption | contradiction
  cases (read_room_iff ..).mp space <;> first | assumption | contradiction

end Http1EngineReturns
