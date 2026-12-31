import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Rejected
import Http1Engine.Effect.Returns.ReadDecoder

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

open fictionet_proto_http1 http1.decoder

theorem end_body_returns (held : RetryQueues s) (fit : PendingFits s.rules)
    (space : s.parked.val < Usize.max) (base : Usize) :
    ∃ next, rules.Http1.decoded aR aM cB hH kK cC s .EndBody base = ok next ∧
      RetryQueues next ∧ BodyRoom next := by
  by_cases body : ∃ rd, s.read = .Body rd
  · obtain ⟨rd, reading⟩ := body
    have queue : RetryQueues { s with head_at := base, hidden_field := none } := held
    obtain ⟨_, complete⟩ := receive_end_returns aR aM cB hH kK cC queue fit space rd
    refine ⟨_, (decoded_iff ..).mpr (.endBody rfl rd reading complete),
      receive_end_retryQueues aR aM cB hH kK cC queue complete, ?_⟩
    exact fun _ eq => absurd eq (receive_end_done aR aM cB hH kK cC complete _)
  have off := not_exists.mp body
  exact ⟨_, (decoded_iff ..).mpr (.endOther rfl off rfl), held, fun _ eq => absurd eq (off _)⟩

theorem reject_event_returns (held : RetryQueues s) (fit : PendingFits s.rules)
    (space : s.rules.stop_requests = false → s.rules.errors.val < Usize.max ∧ s.rules.last.val < Usize.max)
    (packed : Offer.Packed s.decoder.rows.list.val s.decoder.fields.val HEAD.val)
    (read : ∀ b, Returns (aR.as_ref b)) (base : Usize) (err : http1.head.RequestError) :
    ∃ next, rules.Http1.decoded aR aM cB hH kK cC s (.RejectedHead err) base = ok next ∧
      RetryQueues next ∧ BodyRoom next := by
  have queue : RetryQueues { s with head_at := base, hidden_field := none } := held
  obtain ⟨_, rejected⟩ := rejected_returns aR aM cB hH kK cC queue fit space packed read err
  refine ⟨_, (decoded_iff ..).mpr (.rejHead err rfl rejected),
    server_rejected_retryQueues aR aM cB hH kK cC queue rejected, ?_⟩
  cases (server_rejected_iff ..).mp rejected <;> simp_all only [BodyRoom, reduceCtorEq, false_implies, implies_true]

theorem RunInv.decoder_side (state : RunInv s) : s.decoder.server = s.server := by
  cases state with
  | server h => exact h.dec_server.trans h.is_server.symm
  | client h => exact h.dec_server.trans h.is_client.symm

private theorem eof_decode {did} (path : Underway aR aM cB hH kK cC s did)
    (live : s.connection.live = true) (space : s.parked.val < Usize.max)
    (read : ∀ b, Returns (aR.as_ref b)) :
    ∃ mid, EosDecOutcome aR aM cB hH kK cC s mid ∧ RetryQueues mid ∧ BodyRoom mid := by
  have queue := path.safe.left
  have fit := path.safe.right.left.left
  obtain ⟨request, room⟩ := Underway.counts aR aM cB hH kK cC path live
  by_cases started : s.reading.started = true ∧ s.read ≠ .Discard
  case neg => exact ⟨_, .skipped (by grind only) rfl, queue, room⟩
  obtain ⟨⟨out, d⟩, ended⟩ := path.end_returns
  let mid := { s with decoder := d, reading := { s.reading with started := false, settled := true } }
  have held : RetryQueues mid := queue
  have facts := decoder_end_meta s.decoder ended
  have options : out.event = none ∨ out.event = some .EndBody ∨
      ∃ err, out.event = some (.RejectedHead err) := by
    by_cases head : s.decoder.state = .Head
    · exact (facts.head_event head).imp_right Or.inr
    · exact (facts.non_head_event head).imp_right Or.inl
  rcases options with silent | body | ⟨err, ev⟩
  · exact ⟨_, .decNone started out d ended silent rfl, held, room⟩
  · obtain ⟨_, call, safe, done⟩ := end_body_returns aR aM cB hH kK cC held fit space 0#usize
    exact ⟨_, .decEvent started out d ended _ body call, safe, done⟩
  · have side : s.server = true := by
      rw [← path.invariant.decoder_side]
      cases side : s.decoder.server
      · have legal := facts.client_event side
        grind only
      · rfl
    have packed := (path.decoder.offer.eof ended).2 (.inr ⟨err, ev⟩)
    obtain ⟨_, call, safe, done⟩ := reject_event_returns aR aM cB hH kK cC held fit
      (request side) packed read 0#usize err
    exact ⟨_, .decEvent started out d ended _ ev call, safe, done⟩

theorem end_of_stream_returns {did} (path : Underway aR aM cB hH kK cC s did)
    (live : s.connection.live = true) (space : s.parked.val < Usize.max)
    (read : ∀ b, Returns (aR.as_ref b)) :
    Returns (rules.Http1.end_of_stream aR aM cB hH kK cC s) := by
  cases below : s.below with
  | Open => exact ⟨_, (end_of_stream_iff ..).mpr (.notEnded (.inl below) rfl)⟩
  | Failed => exact ⟨_, (end_of_stream_iff ..).mpr (.notEnded (.inr below) rfl)⟩
  | Ended ending =>
    cases settled : s.reading.settled
    case true => exact ⟨_, (end_of_stream_iff ..).mpr (.alreadySettled ending below settled rfl)⟩
    obtain ⟨mid, first, queue, room⟩ := eof_decode aR aM cB hH kK cC path live space read
    obtain ⟨_, tail⟩ := eof_tail_returns aR aM cB hH kK cC queue room ending
    exact ⟨_, (end_of_stream_iff ..).mpr (.ran ending below settled mid _ first tail rfl)⟩

end Http1EngineReturns
