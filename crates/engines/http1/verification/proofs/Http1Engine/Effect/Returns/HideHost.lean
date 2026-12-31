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
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts Http1EngineRules

private theorem host_loop (s : Engine) (read : ∀ b, Returns (aR.as_ref b)) (i : Usize) :
    Returns (rules.Http1.hide_host_loop aR aM cB hH kK cC s.config
      s.clock s.server s.decoder s.encoder s.read s.write s.rules s.exchanges s.oldest
      s.handed s.pending_handoff s.now s.last_activity s.wire s.front s.wire_octets
      s.user s.user_octets s.parked s.abandoned s.segment s.carry s.head_at
      s.below s.overrun s.connection s.reading s.history i) := by
  generalize distance : s.decoder.fields.val - i.val = n
  induction n generalizing i with
  | zero =>
    have past : ¬ i < s.decoder.fields := by scalar_tac
    rw [rules.Http1.hide_host_loop.eq_1]
    simp only [fictionet_proto_http1.http1.decoder.Decoder.impl.fields, bind_ok, past, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ n ih =>
    have before : i.val < s.decoder.fields.val := by omega
    obtain ⟨k, add, inc⟩ := Loop.loopIndex_next i s.decoder.fields before
    have again := ih k (by omega)
    obtain ⟨field, get⟩ := read_field s.decoder i
    rw [rules.Http1.hide_host_loop.eq_1]
    simp only [fictionet_proto_http1.http1.decoder.Decoder.impl.fields, bind_ok,
      (UScalar.lt_equiv _ _).mpr before, ↓reduceIte, get, add]
    cases field with
    | none => exact again
    | some line =>
      obtain ⟨bytes, octets⟩ := octets_returns aR aM cB hH kK cC
        { s with hidden_field := none } read
      obtain ⟨label, part⟩ := part_returns bytes line.name.start line.name.end
      obtain ⟨same, compare⟩ := CountedFields.same label
        (Array.to_slice (Array.make 4#usize [104#u8, 111#u8, 115#u8, 116#u8]))
      simp only [octets, part, compare, bind_ok, lift]
      split
      · exact ⟨_, rfl⟩
      · exact again

theorem hide_host_returns (held : RetryQueues s) (read : ∀ b, Returns (aR.as_ref b))
    (absolute : Bool) :
    ∃ next, rules.Http1.hide_host aR aM cB hH kK cC s absolute = ok next ∧
      next.parked = s.parked ∧ RetryQueues next := by
  obtain ⟨_, found⟩ := host_loop aR aM cB hH kK cC s read 0#usize
  cases absolute <;> simp only [rules.Http1.hide_host, found, bind_ok, ↓reduceIte,
    Bool.false_eq_true] <;> exact ⟨_, rfl, rfl, held⟩

end Http1EngineReturns
