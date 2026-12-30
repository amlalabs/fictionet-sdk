import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Rejected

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

private theorem show_loop (s : Engine) (read : ∀ b, Returns (aR.as_ref b)) (count : Usize)
    (a : Array Usize LINES) (over : Bool) (visible i : Usize) :
    Returns (rules.Http1.expose_request_fields_loop aR aM cB hH kK cC s.config
      s.clock s.server s.decoder s.encoder s.read s.write s.rules s.exchanges s.oldest
      s.handed s.pending_handoff s.now s.last_activity s.wire s.front s.wire_octets
      s.user s.user_octets s.parked s.abandoned s.segment s.carry s.head_at a
      s.below over s.connection s.reading s.history visible i count) := by
  generalize distance : count.val - i.val = n
  induction n generalizing a over visible i with
  | zero =>
    have past : ¬ i < count := by scalar_tac
    rw [rules.Http1.expose_request_fields_loop.eq_1]
    simp only [past, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ n ih =>
    have before : i.val < count.val := by omega
    obtain ⟨k, add, inc⟩ := Loop.loopIndex_next i count before
    have again := fun a b v => ih a b v k (by omega)
    obtain ⟨field, get⟩ := read_field s.decoder i
    rw [rules.Http1.expose_request_fields_loop.eq_1]
    simp only [(UScalar.lt_equiv _ _).mpr before, ↓reduceIte, get, bind_ok, add]
    cases field
    case none => simpa only [bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair] using again a over visible
    case some line =>
      let mid := { s with field_rows := a, overrun := over, visible_fields := none }
      obtain ⟨bytes, octets⟩ := octets_returns aR aM cB hH kK cC mid read
      obtain ⟨label, part⟩ := part_returns bytes line.name.start line.name.end
      obtain ⟨same, compare⟩ := CountedFields.same label
        (Array.to_slice (Array.make 4#usize [104#u8, 111#u8, 115#u8, 116#u8]))
      unfold mid at octets
      simp only [octets, part, compare, bind_ok, lift]
      split
      case isFalse => simpa only [bind_ok, uncurry_apply_pair] using again a over visible
      split
      case isFalse => simpa only [bind_ok, uncurry_apply_pair] using again a true visible
      rename_i room
      have valid : visible.val < a.val.length := by simp; scalar_tac
      obtain ⟨v, plus, _⟩ := Http1Bridge.usize_add_ok visible 1#usize (by scalar_tac)
      simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem valid, plus, bind_ok]
      exact again (a.set visible i) over v

theorem expose_returns (held : RetryQueues s) (read : ∀ b, Returns (aR.as_ref b)) (absolute : Bool) :
    ∃ next, rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute = ok next ∧
      next.parked = s.parked ∧ RetryQueues next := by
  cases absolute
  · exact ⟨_, (expose_request_fields_iff ..).mpr (.relative rfl rfl), rfl, held⟩
  refine (show_loop aR aM cB hH kK cC (s := s) read s.decoder.fields
    s.field_rows s.overrun 0#usize 0#usize).elim fun result loop => ?_
  obtain ⟨a, b, visible⟩ := result
  exact ⟨_, (expose_request_fields_iff ..).mpr (.absolute rfl _ rfl a b visible loop rfl), rfl, held⟩

end Http1EngineReturns
