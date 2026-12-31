import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.CopyValues
import Http1Engine.Effect.Returns.ReadCounts
import Http1Engine.Effect.Http1.RetryRequestSend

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

theorem receive_request_returns {r : connection.Rules PENDING}
    (fit : PendingFits r)
    (space : r.stop_requests = false → r.errors.val < Usize.max ∧ r.last.val < Usize.max)
    (info : connection.Info) : ∃ number next, r.receive_request info = ok (number, next) := by
  cases stopped : r.stop_requests
  case true => exact ⟨_, _, (receive_request_iff ..).mpr (.stopped stopped rfl rfl)⟩
  have add : ∃ n next, r.insert info = ok (n, next) := by
    by_cases full : r.pending ≥ PENDING
    · exact ⟨_, _, (insert_iff ..).mpr (.full full rfl rfl)⟩
    obtain ⟨_, slot⟩ := slot_returns r r.pending fit.1 fit.2.1
    exact insert_at_slot info (space stopped).2 (fun _ => (space stopped).1) full slot
  obtain ⟨n, _, added⟩ := add
  cases n
  · exact ⟨_, _, (receive_request_iff ..).mpr (.insertNone stopped _ added rfl rfl)⟩
  cases close : info.close
  · exact ⟨_, _, (receive_request_iff ..).mpr (.open_ stopped _ _ added close rfl rfl)⟩
  by_cases err : info.error = none
  · exact ⟨_, _, (receive_request_iff ..).mpr (.closeNoErr stopped _ _ added close err rfl rfl)⟩
  exact ⟨_, _, (receive_request_iff ..).mpr (.closeErr stopped _ _ added close err rfl rfl)⟩

theorem error_for_returns (err : http1.head.RequestError) : Returns (rules.error_for err) := by
  cases err <;> simp [Returns, rules.error_for]
  split <;> exact ⟨_, rfl⟩

private theorem rejection_prefix (fit : PendingFits s.rules)
    (space : s.rules.stop_requests = false → s.rules.errors.val < Usize.max ∧ s.rules.last.val < Usize.max)
    (packed : Offer.Packed s.decoder.rows.list.val s.decoder.fields.val HEAD.val)
    (read : ∀ b, Returns (aR.as_ref b)) (err : http1.head.RequestError) :
    Nonempty (ServerRejectedPrefix aR aM cB hH kK cC s err) := by
  obtain ⟨reason, reasonEq⟩ := error_for_returns err
  obtain ⟨bytes, octets⟩ := octets_returns aR aM cB hH kK cC s read
  obtain ⟨method, part⟩ := part_returns bytes s.decoder.request.method.start s.decoder.request.method.end
  obtain ⟨req, received⟩ := received_request_returns aR aM cB hH kK cC packed read
  let info := { connection.Info.IDLE with
    asked := (method_facts_spec method).asked, close := true, received := true,
    error := some (reason, errorStatusVal reason),
    traits := { connection.Info.IDLE.traits with modern := true, idempotent := true } }
  obtain ⟨o, rr, record⟩ := receive_request_returns fit space info
  exact ⟨{
    reason, status := errorStatusVal reason, rh := s.decoder.request, oc := bytes, s1 := method,
    asked := _, safe := _, idem := _, req, info, o, rr,
    hreason := reasonEq, hst := error_status_eq _, hrh := decoder_request_head_eq _,
    hoct := octets, hpart := part, hmf := method_facts_eq _, hreq := received,
    hinfo := by constructor <;> simp [info, connection.Info.IDLE], hrr := record }⟩

theorem rejected_returns (held : RetryQueues s) (fit : PendingFits s.rules)
    (space : s.rules.stop_requests = false → s.rules.errors.val < Usize.max ∧ s.rules.last.val < Usize.max)
    (packed : Offer.Packed s.decoder.rows.list.val s.decoder.fields.val HEAD.val)
    (read : ∀ b, Returns (aR.as_ref b)) (err : http1.head.RequestError) :
    Returns (rules.Http1.server_rejected aR aM cB hH kK cC s err) := by
  obtain ⟨p⟩ := rejection_prefix aR aM cB hH kK cC (s := s) fit space packed read err
  cases result : p.o with
  | none =>
    exact ⟨_, (server_rejected_iff ..).mpr (.overrun p _ result (rules_end_requests_eq _) rfl)⟩
  | some n =>
    have queue : RetryQueues { s with rules := p.rr } := held
    obtain ⟨row, mid, add⟩ := insert_returns aR aM cB hH kK cC { s with rules := p.rr } n none
    have after := insert_retryQueues aR aM cB hH kK cC queue add
    let event : Event B := .RequestRejected n p.status p.reason
    cases row with
    | none =>
      obtain ⟨_, emit⟩ := emit_returns aR aM cB hH kK cC after event rfl rfl
      exact ⟨_, (server_rejected_iff ..).mpr (.insertNone p n mid _ result add emit rfl)⟩
    | some i =>
      obtain ⟨back, get, _⟩ := TableProofs.get_mut_spec mid.exchanges i
      let old := mid.exchanges.rows.val[i.val]?.bind TableProofs.valueOf
      have updated : RetryQueues { mid with
        exchanges := old.elim (back none) (fun ex => back (some { ex with request := p.req })) } := after
      obtain ⟨_, emit⟩ := emit_returns aR aM cB hH kK cC updated event rfl rfl
      exact ⟨_, (server_rejected_iff ..).mpr (.inserted p n i mid _ old back result add get emit rfl)⟩

end Http1EngineReturns
