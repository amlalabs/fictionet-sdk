import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Expose
import Http1Engine.Effect.Returns.HeadDispatch
import Http1Engine.Effect.Http1.RetrySelection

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

open CountedFields

private theorem offers_loop (calls : HeadCalls hH) (head : H) (protocol octets : Slice U8)
    (count : Usize) (found : Bool) (i : Usize) :
    Returns (fields.offers_loop hH head protocol octets count found i) := by
  rw [fields.offers_loop.eq_1]
  split
  · exact ⟨_, rfl⟩
  split
  case isFalse => exact ⟨_, rfl⟩
  rename_i before
  obtain ⟨k, inc, value⟩ := Loop.loopIndex_next i count (by scalar_tac)
  obtain ⟨row, get⟩ := calls.field head i
  cases row with
  | none =>
    simp only [get, bind_ok, inc]
    exact offers_loop calls head protocol octets count false k
  | some field =>
    obtain ⟨nm, label⟩ := part_returns octets field.name.start field.name.end
    obtain ⟨v, span⟩ := part_returns octets field.value.start field.value.end
    obtain ⟨_, check⟩ := same nm requestUpgradeName
    obtain ⟨_, listed⟩ := Response.lists v protocol false 0#usize
    unfold requestUpgradeName at check
    simp only [get, label, lift, check, span, fields.lists_protocol, listed, bind_ok, inc]
    exact offers_loop calls head protocol octets count _ k
termination_by count.val - i.val
decreasing_by all_goals scalar_tac

private theorem all_loop (calls : HeadCalls hH) (head : H) (v : Slice U8)
    (all : Bool) (i : Usize) : Returns (fields.offers_all_loop hH head v all i) := by
  rw [fields.offers_all_loop.eq_1]
  split
  case isFalse => exact ⟨_, rfl⟩
  rename_i step
  obtain ⟨room, inside⟩ := cursor (v := v) step
  refine (member v i room inside).elim fun m spec => ?_
  obtain ⟨read, more, lo, hi⟩ := spec
  obtain ⟨view, part, _⟩ := part_spec v m.start m.end lo hi
  obtain ⟨bytes, data⟩ := calls.octets head
  obtain ⟨count, size⟩ := calls.count head
  obtain ⟨_, offered⟩ := offers_loop hH calls head view bytes count false 0#usize
  simp only [read, part, fields.offers, data, size, offered, bind_ok]
  exact all_loop calls head v _ m.next
termination_by v.length + 1 - i.val
decreasing_by omega

private theorem line_returns (s : Engine) (ops : Supplied aR aM cB hH kK cC) (i : Usize) :
    Returns (rules.Http1.line_offered aR aM cB hH kK cC s i) := by
  obtain ⟨row, get⟩ := read_field s.decoder i
  cases row
  · simp [Returns, rules.Http1.line_offered, get]
  rename_i field
  obtain ⟨bytes, data⟩ := octets_returns aR aM cB hH kK cC s ops.read
  obtain ⟨nm, label⟩ := part_returns bytes field.name.start field.name.end
  obtain ⟨v, span⟩ := part_returns bytes field.value.start field.value.end
  obtain ⟨_, check⟩ := same nm requestUpgradeName
  unfold requestUpgradeName at check
  simp only [rules.Http1.line_offered, get, data, label, span, check, bind_ok, lift, TableProofs.get_spec]
  split
  case isFalse => exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · unfold fields.offers_all
    exact all_loop hH (RetryCalls.of_callbacks hH kK ops.head ops.knowledge).heads _ _ _ _

theorem selects_offered_returns (s : Engine) (ops : Supplied aR aM cB hH kK cC) :
    Returns (rules.Http1.selects_offered aR aM cB hH kK cC s) := by
  have loop (all : Bool) (i : Usize) :
      Returns (rules.Http1.selects_offered_loop aR aM cB hH kK cC s.config s.clock s.server
        s.decoder s.encoder s.read s.write s.rules s.exchanges s.oldest s.handed s.pending_handoff
        s.now s.last_activity s.wire s.front s.wire_octets s.user s.user_octets s.parked s.abandoned
        s.segment s.carry s.head_at s.field_rows s.visible_fields s.below s.overrun s.connection
        s.reading s.history s.decoder.fields all i) := by
    generalize distance : s.decoder.fields.val - i.val = n
    induction n generalizing all i with
    | zero =>
      have past : ¬ i < s.decoder.fields := by scalar_tac
      rw [rules.Http1.selects_offered_loop.eq_1]
      cases all <;> simp [Returns, past]
    | succ n ih =>
      have before : i < s.decoder.fields := by scalar_tac
      obtain ⟨k, inc, value⟩ := Loop.loopIndex_next i s.decoder.fields (by omega)
      obtain ⟨_, check⟩ := line_returns aR aM cB hH kK cC s ops i
      rw [rules.Http1.selects_offered_loop.eq_1]
      split
      · simp only [inc, check, bind_ok]
        exact ih _ k (by omega)
      · exact ⟨_, rfl⟩
  simp only [rules.Http1.selects_offered, fictionet_proto_http1.http1.decoder.Decoder.impl.fields, bind_ok]
  exact loop true _

end Http1EngineReturns
