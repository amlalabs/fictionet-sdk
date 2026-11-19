import TlsTrace.Relation

namespace TlsTrace
open Tls

inductive Failure where
  | recordShape (index : Nat)
  /-- a protected record the capture could not open (`Record.unopened`) -/
  | unopened (index : Nat)
  | handshakeLayout (index : Nat)
  | recordPhase (index : Nat)
  /-- an unprotected alert after a ServerHello (RFC 8446 6, `AlertPhaseOk`) -/
  | plaintextAlertAfterServerHello (index : Nat)
  | unknownHandshake (index : Nat) (msgType : UInt8)
  | handshakeOrder (index : Nat) (msgType : UInt8)
  | incompleteHandshake
  | missingCloseAlert (fromServer : Bool)
  /-- the sender left a handshake message unfinished at the end -/
  | unfinishedMessage (fromServer : Bool)
  /-- `Aborts`: the handshake reached the connected stage -/
  | handshakeCompleted
  /-- `Aborts`: the last record is not a fatal alert -/
  | notEndedByFatalAlert
deriving DecidableEq, Repr

def orderFailures : Progress → List (Nat × HandshakeEvent) → List Failure
  | s, [] => if s.stage = .connected then [] else [.incompleteHandshake]
  | s, (i, e) :: es =>
    match advance s e with
    | none => [.handshakeOrder i e.body.msgType]
    | some t => orderFailures t.val es

def phaseFailure (prior : List Record) (r : Record) (i : Nat) : List Failure :=
  if RecordPhaseOk prior r then []
  else if r.kind = ContentType.alert ∧ r.protected = false ∧ serverHelloSeen prior then
    [.plaintextAlertAfterServerHello i]
  else [.recordPhase i]

def recordFailures (rs : List Record) : List Failure :=
  rs.zipIdx.flatMap fun (r, i) =>
    (if r.unopened then [Failure.unopened i]
      else if RecordOk (i == 0) r then [] else [Failure.recordShape i]) ++
    (if LayoutOk (rs.take i) r then [] else [.handshakeLayout i]) ++
    phaseFailure (rs.take i) r i

def bodyFailures (rs : List Record) : List Failure :=
  rs.zipIdx.flatMap fun (r, i) =>
    (r.messagesAt (rs.take i)).filterMap fun m =>
      if (decodeBody m).isSome then none else some (Failure.unknownHandshake i m.msgType)

def indexedEvents (rs : List Record) : List (Nat × HandshakeEvent) :=
  rs.zipIdx.flatMap fun (r, i) =>
    (r.messagesAt (rs.take i)).filterMap fun m =>
      (decodeBody m).map fun body => (i, ⟨r.fromServer, body⟩)

def failures (rs : List Record) : List Failure :=
  recordFailures rs ++ bodyFailures rs ++
    (if (bodyFailures rs).isEmpty then orderFailures {} (indexedEvents rs) else []) ++
    ([false, true].filterMap fun b => if CloseOk rs b then none else some (.missingCloseAlert b)) ++
    ([false, true].filterMap fun b => if pendingOf rs b = [] then none else some (.unfinishedMessage b))

/-- The clauses of `Aborts` that a trace fails: the record failures, the
handshake order failures except an incomplete handshake (which `Aborts`
expects), a completed handshake, and a last record that is not a fatal
alert. -/
def abortFailures (rs : List Record) : List Failure :=
  recordFailures rs ++ bodyFailures rs ++
    (if (bodyFailures rs).isEmpty then
      match orderFailures {} (indexedEvents rs) with
      | [] => [.handshakeCompleted]
      | [.incompleteHandshake] => []
      | fs => fs
    else []) ++
    (if EndsInFatalAlert rs then [] else [.notEndedByFatalAlert])

end TlsTrace
