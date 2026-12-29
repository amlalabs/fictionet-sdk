import Http1Engine.Effect.Http1.RetrySelection
import Http1Engine.Top.RetryFinishWith

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

theorem Offers.of_reached (reached : RetryReached aR aM cB hH kK cC s) :
    Offers HEAD s.exchanges :=
  (WriterSafe.of_reached aR aM cB hH kK cC reached).2.2.1

theorem Offers.not_full (held : Offers HEAD s.exchanges) : ¬ Response.FullOffer s := by
  rintro ⟨req, get, full⟩
  rw [TableProofs.get_spec, ok.injEq] at get
  cases row : s.exchanges.rows.val[s.oldest.val]? with
  | none => simp [row] at get
  | some entry =>
    cases entry with
    | none => simp [row, TableProofs.valueOf] at get
    | some pair =>
      obtain ⟨key, ex⟩ := pair
      simp [row, TableProofs.valueOf] at get
      subst req
      cases offer : ex.request.upgrade with
      | none => simp [offer] at full
      | some v =>
        have bound := held _ key ex row v offer
        have top : v.val.length = Usize.max := by simpa [offer, alloc.vec.Vec.deref] using full
        scalar_tac

/-- Advancing the clock leaves all saved offers in place. The room result
accounts for the response fields, independently of the request. -/
theorem Response.selection_of_room {now h ctx version status reason room kind drain returned needed}
    {timed : Engine} (reached : RetryReached aR aM cB hH kK cC s)
    (refused : Http1.take_above aR aM cB hH kK cC s now
      (.Response h ctx version status reason room kind drain) = ok (.Err (.Room returned needed), next))
    (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed) :
    ∃ b, rules.Http1.response_selects_offered aR aM cB hH kK cC timed h = ok b := by
  have same : timed.exchanges = s.exchanges := by
    rw [http1_time_eq, ok.injEq] at time
    subst timed
    split <;> rfl
  have held := Offers.frame same (Offers.of_reached aR aM cB hH kK cC reached)
  obtain ⟨_, counted, bound⟩ := Response.section_of_room aR aM cB hH kK cC refused
  exact Response.selection_returns aR aM cB hH kK cC counted bound held.not_full

end Http1EnginePorts
