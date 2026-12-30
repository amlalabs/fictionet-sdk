import Http1Engine.Effect.Rules.IsPending
import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.EofTail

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

private theorem record_end {r : connection.Rules PENDING} (fit : PendingFits r) (n : U64) :
    Returns (r.content_end n) := by
  obtain ⟨i, row⟩ := fit.row n
  by_cases inside : i < PENDING
  · have valid : i.val < r.rows.val.length := by rw [rows_length]; scalar_tac
    exact ⟨_, (content_end_iff ..).mpr (.updated i row inside _ (List.getElem?_eq_getElem valid) rfl)⟩
  exact ⟨_, (content_end_iff ..).mpr (.missed i row inside rfl)⟩

private theorem end_event (held : RetryQueues s) (rd : Receiving) (count : Usize)
    (space : count ≠ 0#usize → s.parked.val < Usize.max) :
    ∃ mid, (if rd.discard then ok s else
      rules.Http1.emit aR aM cB hH kK cC s (.EndMessage rd.number count)) = ok mid ∧
      RetryQueues mid := by
  split
  · exact ⟨_, rfl, held⟩
  obtain ⟨_, emit⟩ := emit_sized_returns aR aM cB hH kK cC held (.EndMessage rd.number count)
    (n := 0#usize) rfl (by scalar_tac) (by simpa [emitParks] using space)
  exact ⟨_, emit, emit_retryQueues aR aM cB hH kK cC held emit⟩

theorem finish_receive_returns (held : RetryQueues s) (fit : s.server = true → PendingFits s.rules)
    (rd : Receiving) (count : Usize) (space : count ≠ 0#usize → s.parked.val < Usize.max) :
    Returns (rules.Http1.finish_receive aR aM cB hH kK cC s rd count) := by
  have pending := is_pending_returns s.rules rd.number
  obtain ⟨pend, query⟩ := pending
  cases side : s.server
  case true =>
    obtain ⟨r, saved⟩ := record_end (fit side) rd.number
    have read : Returns (if r.stop_requests then ok Read.Discard
        else if rd.after.connect then if pend then rules.after_request rd.close true else ok Read.Head
        else rules.after_request rd.close false) := by
      simp only [after_request_eq]
      split_ifs <;> exact ⟨_, rfl⟩
    obtain ⟨mode, change⟩ := read
    have queue : RetryQueues { s with read := mode, rules := r } := held
    obtain ⟨_, emit, _⟩ := end_event aR aM cB hH kK cC queue rd count space
    exact ⟨_, (finish_receive_iff ..).mpr (.server side pend r mode query saved change emit)⟩
  let mid := { s with history := { s.history with last_complete_closed := rd.after.explicit } }
  cases stop : rd.after.close_after
  · have queue : RetryQueues { mid with read := .Head } := held
    obtain ⟨_, emit, _⟩ := end_event aR aM cB hH kK cC queue rd count space
    exact ⟨_, (finish_receive_iff ..).mpr (.clientHead side stop pend query emit)⟩
  · have queue : RetryQueues { mid with read := .Ended } := held
    obtain ⟨_, emit, after⟩ := end_event aR aM cB hH kK cC queue rd count space
    obtain ⟨_, close⟩ := close_returns aR aM cB hH kK cC after
    exact ⟨_, (finish_receive_iff ..).mpr (.clientClose side stop pend _ query emit close)⟩

theorem receive_end_returns (held : RetryQueues s) (fit : PendingFits s.rules)
    (space : s.parked.val < Usize.max) (rd : Receiving) :
    Returns (rules.Http1.receive_end aR aM cB hH kK cC s rd) := by
  have queue : RetryQueues { s with last_activity := s.now } := held
  obtain ⟨_, done⟩ := finish_receive_returns aR aM cB hH kK cC queue (fun _ => fit)
    rd s.decoder.fields (fun _ => space)
  exact ⟨_, (receive_end_iff ..).mpr ⟨{
    s_act := _, tr := _, hact := active_eq .., htr := rfl, hfr := done }⟩⟩

theorem receive_end_done {rd}
    (run : rules.Http1.receive_end aR aM cB hH kK cC s rd = ok next) :
    ∀ body, next.read ≠ .Body body := by
  obtain ⟨read⟩ := (receive_end_iff ..).mp run
  obtain ⟨post⟩ := finish_receive_effect aR aM cB hH kK cC _ _ _ _ read.hfr
  refine post.after.elim (fun ending => ?_) (fun keep => ?_)
  ·
    have close := ending.right.right
    rw [(close_core aR aM cB hH kK cC _ _ close).read]
    simp
  ·
    rw [keep.right, post.core1.read]
    have modes := post.rules_step
    simp only [after_request_eq, ok_eq_ok] at modes
    grind only

end Http1EngineReturns
