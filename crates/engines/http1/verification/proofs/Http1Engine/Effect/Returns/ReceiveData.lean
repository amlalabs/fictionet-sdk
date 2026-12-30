import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.RetryRest
import Http1Engine.Effect.Http1.RetryFinishSending
import Http1Engine.Effect.Http1.ReceiveData

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns Http1EnginePorts
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {did : Bool}
open Http1EngineRules
open Http1EngineLengthBody (octets_len usize_saturating_sub_val)

private theorem record_content (fit : PendingFits s.rules) (n : U64) :
    Returns (if s.server then connection.Rules.content s.rules n else ok s.rules) := by
  split
  · obtain ⟨i, row⟩ := fit.row n
    by_cases inside : i < PENDING
    · have valid : i.val < s.rules.rows.val.length := by rw [rows_length]; scalar_tac
      exact ⟨_, (content_iff ..).mpr (.updated i row inside _ (List.getElem?_eq_getElem valid) rfl)⟩
    · exact ⟨_, (content_iff ..).mpr (.missed i row inside rfl)⟩
  · exact ⟨_, rfl⟩

theorem receive_data_returns (ops : Supplied aR aM cB hH kK cC)
    (held : RetryQueues s) (fit : PendingFits s.rules) (rd : Receiving) :
    Returns (rules.Http1.receive_data aR aM cB hH kK cC s rd) := by
  simp only [Returns, receive_data_iff]
  cases carry : s.carry
  case none => exact ⟨_, .noCarry carry rfl⟩
  case some span =>
    obtain ⟨r, server⟩ := record_content fit rd.number
    cases discard : rd.discard
    case true => exact ⟨_, .discarded _ _ _ carry server discard (active_eq ..) rfl⟩
    by_cases full : s.user_octets ≥ s.config.user_octets
    · exact ⟨_, .full _ _ carry server discard full rfl⟩
    obtain ⟨space, sub, spaceVal⟩ := TableProofs.ok_of_spec
      (Usize.sub_spec (x := s.config.user_octets) (y := s.user_octets) (by scalar_tac))
    let len := core.num.Usize.saturating_sub span.end span.start
    let count := if len < space then len else space
    have within : count.val ≤ span.end.val - span.start.val ∧ count.val ≤ space.val := by
      have length : len.val = span.end.val - span.start.val := usize_saturating_sub_val _ _
      unfold count
      split <;> scalar_tac
    obtain ⟨cut, add, total⟩ := Http1Bridge.usize_add_ok span.start count (by scalar_tac)
    cases seg : s.segment
    case none =>
      exact ⟨_, .noSegment _ _ _ len count _ carry server discard full sub rfl rfl add seg rfl⟩
    case some piece =>
      obtain ⟨bytes, part, bound⟩ := octets_part_bound aR cB ops.clone piece.bytes span.start cut
      have size := OctetsProofs.len_spec aR bytes
      have amount := octets_len aR bytes _ size
      let ready := { s with
        rules := r, last_activity := s.now
        carry := if cut < span.end then some { span with start := cut } else none }
      have queued : RetryQueues ready := held
      have fits : ready.user_octets.val + (OctetsProofs.length bytes).val ≤ Usize.max := by
        change s.user_octets.val + _ ≤ _
        rw [amount]
        scalar_tac
      obtain ⟨_, sent⟩ := emit_unparked_returns aR aM cB hH kK cC queued
        (.Content rd.number bytes) size fits rfl
      exact ⟨_, .delivered _ _ _ len count _ _ _ ready _ carry server discard full sub rfl rfl add
        seg part (active_eq ..) sent rfl⟩

end Http1EngineReturns
