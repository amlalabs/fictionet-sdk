import TlsTrace.Relation

namespace TlsTrace
open Tls

inductive Failure where
  | recordShape (index : Nat)
  | handshakeLayout (index : Nat)
  | recordPhase (index : Nat)
  | unknownHandshake (index : Nat) (msgType : UInt8)
  | handshakeOrder (index : Nat) (msgType : UInt8)
  | incompleteHandshake
  | missingCloseAlert (fromServer : Bool)
deriving DecidableEq, Repr

def orderFailures : Progress → List (Nat × HandshakeEvent) → List Failure
  | s, [] => if s.stage = .connected then [] else [.incompleteHandshake]
  | s, (i, e) :: es =>
    match advance s e with
    | none => [.handshakeOrder i e.body.msgType]
    | some t => orderFailures t.val es

def failures (rs : List Record) : List Failure :=
  let indexed := rs.zipIdx
  let recordFailures := indexed.flatMap fun (r, i) =>
    (if RecordOk (i == 0) r then [] else [Failure.recordShape i]) ++
    (if r.messages.isSome = true ∧ LayoutOk r (r.messages.getD []) then []
      else [.handshakeLayout i]) ++
    (if RecordPhaseOk (rs.take i) r then [] else [.recordPhase i])
  let bodyFailures := indexed.flatMap fun (r, i) =>
    (r.messages.getD []).filterMap fun m =>
      if (decodeBody m).isSome then none else some (Failure.unknownHandshake i m.msgType)
  let events := indexed.flatMap fun (r, i) =>
    (r.messages.getD []).filterMap fun m =>
      (decodeBody m).map fun body => (i, ⟨r.fromServer, body⟩)
  recordFailures ++ bodyFailures ++
    (if bodyFailures.isEmpty then orderFailures {} events else []) ++
    ([false, true].filterMap fun b => if CloseOk rs b then none else some (.missingCloseAlert b))

end TlsTrace
