import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.FailBody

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

private theorem incomplete {s : Http1 B H K C HEAD LINES PENDING USER WIRE} (held : RetryQueues s) (n : U64) (left : Usize) :
    ∃ last, rules.Http1.client_eof_loop aR aM cB hH kK cC s n left = ok last ∧ RetryQueues last := by
  rw [rules.Http1.client_eof_loop.eq_1]
  split
  · rename_i more
    obtain ⟨mid, emit⟩ := emit_returns aR aM cB hH kK cC held (.Error n .Incomplete) rfl rfl
    have queue := emit_retryQueues aR aM cB hH kK cC held emit
    simp at more
    obtain ⟨rest, sub, value⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    simp only [emit, bind_ok, lift, sub]
    exact incomplete queue _ rest
  · exact ⟨_, rfl, held⟩
termination_by left.val
decreasing_by scalar_tac

theorem client_eof_returns (held : RetryQueues s) :
    Returns (rules.Http1.client_eof aR aM cB hH kK cC s) := by
  have queue : RetryQueues { s with connection := { s.connection with peer_ended := true } } := held
  obtain ⟨mid, loop, after⟩ := incomplete aR aM cB hH kK cC queue s.rules.first s.rules.pending
  obtain ⟨_, close⟩ := close_returns aR aM cB hH kK cC after
  exact ⟨_, (client_eof_iff ..).mpr ⟨{
    num := s.rules.first, left := s.rules.pending, s1 := mid,
    hnum := rules_first_eq _, hleft := rules_pending_eq _, hloop := loop, hcl := close }⟩⟩

def BodyRoom (s : Engine) : Prop :=
  ∀ rd, s.read = .Body rd → s.server = true → PendingFits s.rules ∧ s.rules.errors.val < Usize.max

theorem eof_tail_returns (held : RetryQueues s) (room : BodyRoom s)
    (ending : fictionet_interface_byte_stream.ReceiveEnd) :
    ∃ next, EosGeneralTail aR aM cB hH kK cC s next ending := by
  cases mode : s.read with
  | Head =>
    cases side : s.server
    · obtain ⟨_, close⟩ := client_eof_returns aR aM cB hH kK cC held
      exact ⟨_, .clientHead side mode close⟩
    · exact ⟨_, .serverHead side mode ((server_eof_iff ..).mpr ⟨_, rules_end_requests_eq _, rfl⟩)⟩
  | Paused =>
    exact ⟨_, .pausedEof mode ((paused_eof_iff ..).mpr ⟨_, rules_end_requests_eq _, rfl⟩)⟩
  | Ended => exact ⟨_, .endedEof mode rfl⟩
  | Discard =>
    have queue : RetryQueues { s with read := .Ended, connection := { s.connection with peer_ended := true } } := held
    obtain ⟨_, close⟩ := finish_closure_returns aR aM cB hH kK cC queue false
    exact ⟨_, .discardEof mode (by rw [discard_eof_eq]; exact close)⟩
  | Body rd =>
    cases close : rd.to_close
    · obtain ⟨_, fail⟩ := fail_body_returns aR aM cB hH kK cC held (room rd mode) rd .Incomplete 400#u16
      exact ⟨_, .bodyEof rd mode close ((body_eof_iff ..).mpr ⟨_, fail, rfl⟩)⟩
    cases ending with
    | Normal =>
      have queue : RetryQueues { s with read := .Ended, connection := { s.connection with peer_ended := true } } := held
      obtain ⟨_, emit⟩ := emit_returns aR aM cB hH kK cC queue (.EndMessage rd.number 0#usize) rfl rfl
      obtain ⟨_, shut⟩ := close_returns aR aM cB hH kK cC (emit_retryQueues aR aM cB hH kK cC queue emit)
      exact ⟨_, .closeBodyClean rd mode close rfl ((close_body_eof_iff ..).mpr ⟨_, emit, shut⟩)⟩
    | Truncated =>
      have queue : RetryQueues { s with connection := { s.connection with peer_ended := true } } := held
      obtain ⟨_, fail⟩ := fail_body_returns aR aM cB hH kK cC queue (room rd mode) rd .Incomplete 400#u16
      exact ⟨_, .closeBodyBroken rd mode close rfl (by rw [close_body_broken_eq]; exact fail)⟩

end Http1EngineReturns
