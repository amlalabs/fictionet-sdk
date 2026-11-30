import HttpSemantics.Spec.Endpoint

section

namespace HttpSemantics

/-- The effective request target, after version-specific target parsing. -/
structure RequestHead where
  method : Bytes
  scheme : Option Bytes
  authority : Option Bytes
  path : Option Bytes
  fields : List Field
  deriving DecidableEq, Repr

structure ResponseHead where
  status : Nat
  fields : List Field
  deriving DecidableEq, Repr

/-- Both halves of an exchange can deliver content while the other is open. -/
inductive Side where
  | request | response
  deriving DecidableEq, Repr

inductive ExchangeEvent where
  | request (head : RequestHead)
  | informational (head : ResponseHead)
  | response (head : ResponseHead)
  | data (side : Side) (bytes : Bytes)
  | trailers (side : Side) (fields : List Field)
  | endMessage (side : Side)
  | failed (error : MessageError)
  | transportLost
  deriving DecidableEq, Repr

/-- The adapter assigns a connection-local exchange ID. A promised request
    records the parent and has no request body. -/
structure ExchangeDelivery where
  id : Nat
  parent : Option Nat := none
  event : ExchangeEvent
  deriving DecidableEq, Repr

inductive ExchangeCommand where
  | request (head : RequestHead) (last : Bool)
  | informational (head : ResponseHead)
  | response (head : ResponseHead) (last : Bool)
  | data (bytes : Bytes) (last : Bool)
  | trailers (fields : List Field)
  deriving DecidableEq, Repr

inductive ExchangePhase where
  | initial | content | trailers | ended
  deriving DecidableEq, Repr

structure Exchange where
  request : ExchangePhase := .initial
  response : ExchangePhase := .initial
  failed : Bool := false
  deriving DecidableEq, Repr

def ExchangePhase.advance : ExchangePhase → ExchangeEvent → Option ExchangePhase
  | .content, .data .. => some .content
  | .content, .trailers .. => some .trailers
  | .content, .endMessage _ | .trailers, .endMessage _ => some .ended
  | _, _ => none

/-- Streaming delivery order. Complete-message validity, field limits and
    forwarding retain their existing checks in `Endpoint`. -/
def Exchange.accept (s : Exchange) (delivery : ExchangeDelivery) : Option Exchange :=
  if s.failed then none else
  match delivery.event with
  | .request _ =>
    if s.request == .initial then
      some { s with request := if delivery.parent.isSome then .ended else .content }
    else none
  | .informational h =>
    if s.response == .initial && informational h.status then some s else none
  | .response h =>
    if s.response == .initial && statusValid h.status && !informational h.status then
      some { s with response := .content }
    else none
  | .data .request _ | .trailers .request _ | .endMessage .request =>
    (s.request.advance delivery.event).map fun phase => { s with request := phase }
  | .data .response _ | .trailers .response _ | .endMessage .response =>
    (s.response.advance delivery.event).map fun phase => { s with response := phase }
  | .failed _ | .transportLost => some { s with failed := true }

end HttpSemantics

end
