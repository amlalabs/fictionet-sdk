import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Expose
import Http1Engine.Effect.Returns.DecoderEnd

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

open fictionet_proto_http1

private theorem head_events (held : RetryQueues s) (space : s.parked.val < Usize.max)
    (number : U64) (empty : Bool) :
    Returns (do
      let mid ← rules.Http1.emit aR aM cB hH kK cC s (.RequestHead number)
      if empty then rules.Http1.emit aR aM cB hH kK cC mid (.EndMessage number 0#usize)
      else ok mid) := by
  obtain ⟨mid, event⟩ := emit_sized_returns aR aM cB hH kK cC held (.RequestHead number)
    (n := 0#usize) rfl (by scalar_tac) (fun _ => space)
  rw [event, bind_ok]
  split
  · exact emit_returns aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC held event)
      (.EndMessage number 0#usize) rfl rfl
  · exact ⟨_, rfl⟩

private theorem after_fields (held : RetryQueues s) (space : s.parked.val < Usize.max)
    (read : ∀ b, Returns (aR.as_ref b)) (absolute empty modern : Bool) (number : U64)
    (mode : Result Read) (ready : Returns mode) :
    Returns (do
      let shown ← rules.Http1.expose_request_fields aR aM cB hH kK cC s absolute
      let r ← mode
      let active ← rules.Http1.active aR aM cB hH kK cC { shown with
        read := r,
        connection := { shown.connection with peer11 := shown.connection.peer11 || modern } }
      let mid ← rules.Http1.emit aR aM cB hH kK cC active (.RequestHead number)
      if empty then rules.Http1.emit aR aM cB hH kK cC mid (.EndMessage number 0#usize)
      else ok mid) := by
  obtain ⟨_, visible, park, queue⟩ := expose_returns aR aM cB hH kK cC held read absolute
  obtain ⟨_, set⟩ := ready
  rw [visible, bind_ok, set, bind_ok, active_eq, bind_ok]
  apply head_events aR aM cB hH kK cC
  · exact queue
  · simpa only [park] using space

theorem server_head_returns (held : RetryQueues s) (fit : PendingFits s.rules)
    (free : s.parked.val < Usize.max)
    (space : s.rules.stop_requests = false → s.rules.errors.val < Usize.max ∧ s.rules.last.val < Usize.max)
    (packed : Offer.Packed s.decoder.rows.val s.decoder.fields.val HEAD.val)
    (read : ∀ b, Returns (aR.as_ref b)) :
    Returns (rules.Http1.server_head aR aM cB hH kK cC s) := by
  obtain ⟨bytes, octets⟩ := octets_returns aR aM cB hH kK cC s read
  obtain ⟨method, part⟩ := part_returns bytes s.decoder.request.method.start s.decoder.request.method.end
  simp only [rules.Http1.server_head, decoder_request_head_eq, octets, part, method_facts_eq,
    at_least_11_spec, empty_body_eq, bind_ok, uncurry_apply_pair]
  apply bind_returns (by split <;> exact ⟨_, rfl⟩)
  intro connect
  apply bind_returns (by split_ifs <;> exact ⟨_, rfl⟩)
  intro due
  generalize input : connection.Rules.receive_request s.rules _ = call
  obtain ⟨n, r, saved⟩ := receive_request_returns fit space _
  rw [input] at saved
  rw [saved, bind_ok]
  simp only [uncurry_apply_pair]
  cases n
  case none => exact ⟨_, rfl⟩
  case some number =>
    let fresh := { s with rules := r }
    obtain ⟨row, mid, insert⟩ := insert_returns aR aM cB hH kK cC fresh number none
    have same : mid.decoder = s.decoder ∧ mid.parked = s.parked := by
      cases (http1_insert_iff ..).mp insert <;> subst mid <;> exact ⟨rfl, rfl⟩
    have queue := insert_retryQueues aR aM cB hH kK cC (s := fresh) held insert
    unfold fresh at insert
    simp only [insert, bind_ok]
    simp only [uncurry_apply_pair]
    cases row
    case none => exact ⟨_, rfl⟩
    case some i =>
      obtain ⟨_, req⟩ := received_request_returns aR aM cB hH kK cC (s := mid)
        (by rw [same.1]; exact packed) read
      obtain ⟨_, get, _⟩ := TableProofs.get_mut_spec mid.exchanges i
      simp only [req, bind_ok, get]
      simp only [uncurry_apply_pair]
      apply bind_returns (by split <;> exact ⟨_, rfl⟩)
      intro table
      have held' : RetryQueues { mid with exchanges := table } := queue
      have free' : mid.parked.val < Usize.max := by rw [same.2]; exact free
      split <;> apply after_fields aR aM cB hH kK cC held' free' read <;>
        split <;> first | exact ⟨_, after_request_eq ..⟩ | exact ⟨_, rfl⟩

end Http1EngineReturns
