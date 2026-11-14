import HttpRust.Funs
import Http.RequestTie

open Aeneas Aeneas.Std

namespace HttpSourceProofs

open HttpRust.stdlib.protocols.http1

def fieldsModel (r : Fields) : Http.Wire.Fields :=
  { length := r.length.map (·.val)
    transfer := r.transfer
    chunked := r.chunked
    unsupported := r.unsupported_transfer_coding
    close := r.close }

def framingModel : Framing → Http.Framing
  | .Empty => .empty
  | .Length n => .length n.val
  | .Chunked => .chunked
  | .Close => .close

def framingResult : core.result.Result Framing HttpRust.stdlib.protocols.http1.Error →
    Option (Except Http.Wire.Error Http.Framing)
  | .Ok f => some (.ok (framingModel f))
  | .Err .RequestTransferEncoding => some (.error .requestTransferEncoding)
  | .Err .UnsupportedTransferCoding => some (.error .unsupportedTransferCoding)
  | .Err _ => none

/-- The shipping framing decision terminates without a runtime failure and agrees with
the wire model, including both rejected transfer coding cases. -/
theorem request_framing_spec (r : Fields) :
    ∃ result, request_framing r = .ok result ∧
      framingResult result = some (Http.Wire.requestFraming (fieldsModel r)) := by
  rcases r with ⟨length, transfer, chunked, unsupported, close⟩
  cases length <;> cases transfer <;> cases chunked <;> cases unsupported <;>
    simp [request_framing, fieldsModel, framingResult, framingModel,
      Http.Wire.requestFraming, HttpRust.core.option.Option.map_or,
      HttpRust.P.Insts.CoreOpsFunctionFnOnceTupleU64Framing.call_once,
      Framing.Length.constructor]

theorem request_framing_accepted {r : Fields} {f : Framing}
    (h : request_framing r = .ok (.Ok f)) :
    Http.Wire.requestFraming (fieldsModel r) = .ok (framingModel f) := by
  obtain ⟨result, heq, hmodel⟩ := request_framing_spec r
  rw [h] at heq
  have heq' : result = .Ok f := by simpa using heq.symm
  rw [heq'] at hmodel
  exact (Option.some.inj hmodel).symm

/-- Parsing and field accumulation are an explicit boundary: when the existing field
model produces these fields, the shipping decision satisfies the request framing rules. -/
theorem request_framing_is_request {fs : List (Http.Wire.Bytes × Http.Wire.Bytes)}
    {v : Http.Version} {r : Fields} {f : Framing}
    (hf : Http.Wire.fields fs v = .ok (fieldsModel r))
    (hr : request_framing r = .ok (.Ok f)) :
    Http.requestFraming v (Http.RequestTie.teAbs fs) (Http.RequestTie.clAbs fs) =
      .ok (framingModel f) :=
  Http.RequestTie.wire_framing_is_request hf (request_framing_accepted hr)

theorem check_framing_fields_spec (transfer length : Bool) :
    check_framing_fields transfer length =
      .ok (if transfer && length then .Err .TransferEncodingAndContentLength else .Ok ()) := by
  cases transfer <;> cases length <;> rfl

theorem complete_transfer_spec (present : Bool) (r : Fields) :
    complete_transfer present r =
      .ok (if present && !r.transfer then .Err .TransferEncoding else .Ok ()) := by
  cases present <;> cases h : r.transfer <;> simp [complete_transfer, h]

#print axioms request_framing_spec
#print axioms request_framing_is_request
#print axioms check_framing_fields_spec
#print axioms complete_transfer_spec

end HttpSourceProofs
