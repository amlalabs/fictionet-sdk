namespace Rfc8446

/-- RFC 8446 Appendix A.2, expanded at each outgoing handshake message.
Optional retry, early-data and client-authentication paths are explicit. -/
inductive State where
  | start | sendRetry | waitSecondHello | sendServerHello
  | sendEncryptedExtensions | sendCertificateRequest | sendCertificate
  | sendCertificateVerify | sendFinished | waitEndOfEarlyData
  | waitClientCertificate | waitClientCertificateVerify | waitClientFinished
  | connected | closed | failed
  deriving DecidableEq

inductive Message where
  | clientHello | helloRetryRequest | serverHello | encryptedExtensions
  | certificateRequest | serverCertificate | serverCertificateVerify
  | serverFinished | endOfEarlyData | clientCertificate
  | clientCertificateVerify | clientFinished | keyUpdate
  | application | changeCipherSpec | close | invalid
  deriving DecidableEq

/-- `checked` means that all message-specific authentication and structural
checks succeeded. `boundary` means that no bytes follow in this record.
RFC 8446 sections 4.4.4, 4.6.3 and 5.1 require key-changing messages to end
their records. Section 6 permits termination on errors. -/
inductive Step : State → Message → Bool → Bool → State → Prop where
  | clientHello : Step .start .clientHello true true .sendServerHello
  | retry : Step .start .clientHello true true .sendRetry
  | helloRetryRequest : Step .sendRetry .helloRetryRequest true true .waitSecondHello
  | secondHello : Step .waitSecondHello .clientHello true true .sendServerHello
  | serverHello : Step .sendServerHello .serverHello checked true .sendEncryptedExtensions
  | encryptedExtensions : Step .sendEncryptedExtensions .encryptedExtensions checked boundary .sendCertificate
  | requestClientCertificate : Step .sendEncryptedExtensions .encryptedExtensions checked boundary .sendCertificateRequest
  | psk : Step .sendEncryptedExtensions .encryptedExtensions checked boundary .sendFinished
  | certificateRequest : Step .sendCertificateRequest .certificateRequest checked boundary .sendCertificate
  | certificate : Step .sendCertificate .serverCertificate checked boundary .sendCertificateVerify
  | certificateVerify : Step .sendCertificateVerify .serverCertificateVerify checked boundary .sendFinished
  | finished : Step .sendFinished .serverFinished checked true .waitClientFinished
  | finishedWithEarlyData : Step .sendFinished .serverFinished checked true .waitEndOfEarlyData
  | finishedWithClientAuthentication : Step .sendFinished .serverFinished checked true .waitClientCertificate
  | endOfEarlyData : Step .waitEndOfEarlyData .endOfEarlyData true true .waitClientFinished
  | earlyClientAuthentication : Step .waitEndOfEarlyData .endOfEarlyData true true .waitClientCertificate
  | clientCertificate : Step .waitClientCertificate .clientCertificate true boundary .waitClientCertificateVerify
  | emptyClientCertificate : Step .waitClientCertificate .clientCertificate true boundary .waitClientFinished
  | clientCertificateVerify : Step .waitClientCertificateVerify .clientCertificateVerify true boundary .waitClientFinished
  | clientFinished : Step .waitClientFinished .clientFinished true true .connected
  | keyUpdate : Step .connected .keyUpdate true true .connected
  | application : Step .connected .application checked boundary .connected
  | changeCipherSpec (during : s ∈ [State.sendRetry, .waitSecondHello,
      .sendServerHello, .sendEncryptedExtensions, .sendCertificateRequest,
      .sendCertificate, .sendCertificateVerify, .sendFinished,
      .waitEndOfEarlyData, .waitClientCertificate, .waitClientCertificateVerify,
      .waitClientFinished]) : Step s .changeCipherSpec true boundary s
  | close : Step s .close checked boundary .closed
  | closed : Step .closed message checked boundary .closed
  | failed : Step .failed message checked boundary .failed
  | abort : Step s message checked boundary .failed

inductive Reachable : State → Prop where
  | initial : Reachable .start
  | next : Reachable s → Step s message checked boundary t → Reachable t

/-- Concrete record processing must establish these observations after
authentication and before releasing any bytes or replacing any traffic key. -/
structure Observation where
  finishedChecked : Bool
  applicationBytes : Nat
  readKeyChanged : Bool
  writeKeyChanged : Bool
  recordBoundary : Bool

def NoEarlyDelivery (trace : List Observation) : Prop :=
  ∀ before item after, trace = before ++ item :: after →
    0 < item.applicationBytes →
    ∃ earlier ∈ before, earlier.finishedChecked = true

def KeysAtRecordBoundaries (trace : List Observation) : Prop :=
  ∀ item ∈ trace, item.readKeyChanged = true ∨ item.writeKeyChanged = true →
    item.recordBoundary = true

/-- The direct server sends its flight only as the network pulls it. -/
def SendsHandshake (state : State) : Prop :=
  state ∈ [State.sendServerHello, .sendEncryptedExtensions, .sendCertificate,
    .sendCertificateVerify, .sendFinished]

/-- Input is processed before the server flight or after it has been pulled. -/
def ReceivesNetwork (state : State) : Prop :=
  state ∈ [State.start, .waitClientFinished, .connected]

end Rfc8446

namespace Rfc9001

/-- RFC 9001 sections 4 and 5 use independent CRYPTO streams and traffic keys. -/
inductive Level where
  | initial | handshake | application
  deriving DecidableEq

/-- RFC 9001 section 4 assigns ClientHello and ServerHello to Initial and
other authentication messages to Handshake. TLS KeyUpdate is forbidden. -/
def Carries (level : Level) (message : Rfc8446.Message) : Prop :=
  match message with
  | .clientHello | .serverHello => level = .initial
  | .encryptedExtensions | .certificateRequest | .serverCertificate
  | .serverCertificateVerify | .serverFinished | .clientCertificate
  | .clientCertificateVerify | .clientFinished => level = .handshake
  | _ => False

/-- RFC 9001 section 8.2 authenticates the opaque extension in the transcript.
Its contents are interpreted by QUIC rather than TLS. -/
def ParametersCarried (offered received : List UInt8) : Prop := received = offered

/-- RFC 9001 section 4.1.3 requires ordered delivery independently at each
level. A change of encryption level cannot complete a partial message. -/
structure HandshakeBytes where
  level : Level
  offset : Nat
  bytes : List UInt8

def OrderedCrypto (trace : List HandshakeBytes) : Prop :=
  ∀ before item after, trace = before ++ item :: after →
    item.offset = ((before.filter (fun old => old.level == item.level)).map
      (fun old => old.bytes.length)).sum

/-- RFC 8446 sections 5.1 and 7.1: the record containing a key-changing
handshake message is protected with the preceding key generation. -/
def RecordKeyBoundary (message : Rfc8446.Message) (boundary : Bool) : Prop :=
  message ∈ [Rfc8446.Message.serverHello, .serverFinished, .clientFinished,
    .keyUpdate] → boundary = true

end Rfc9001
