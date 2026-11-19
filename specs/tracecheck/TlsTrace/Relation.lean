import TlsTrace.History

namespace TlsTrace
open Tls

/-- Authenticated record observation. Application payloads are projected to
lengths. Handshake and alert fragments retain their observed octets. -/
structure Record where
  fromServer : Bool
  header : Bytes
  kind : UInt8
  fragment : Bytes
  applicationLength : Nat := 0
  padding : Nat := 0

def Record.length (r : Record) : Nat :=
  if r.kind == ContentType.applicationData then r.applicationLength else r.fragment.length

def Record.protected (r : Record) : Bool := r.header.head? == some ContentType.applicationData

def headerBytes (kind : UInt8) (version : UInt16) (length : Nat) : Bytes :=
  u8 kind ++ u16 version ++ be 2 length

def Record.version (r : Record) : UInt16 :=
  UInt16.ofNat ((r.header.getD 1 0).toNat * 256 + (r.header.getD 2 0).toNat)

/-- RFC 8446 sections 5.1, 5.2 and 5.4. The protected case checks the
observable shape for the captured 16-byte-tag suites. AEAD authentication is
provided by the capture decoder. -/
def RecordOk (initial : Bool) (r : Record) : Prop :=
  if r.protected then
    r.header = headerBytes ContentType.applicationData Version.tls12 (r.length + 17 + r.padding) ∧
    (r.kind = ContentType.handshake ∨ r.kind = ContentType.alert ∨
      r.kind = ContentType.applicationData) ∧
    r.length + 1 + r.padding ≤ 2 ^ 14 + 1 ∧
    (r.kind ≠ ContentType.applicationData → r.fragment ≠ []) ∧
    (r.kind = ContentType.alert → r.length = 2)
  else
    r.header = headerBytes r.kind r.version r.fragment.length ∧
    PlainRecordOk initial ⟨r.kind, r.version, r.fragment⟩

instance (initial : Bool) (r : Record) : Decidable (RecordOk initial r) := by
  unfold RecordOk
  split <;> infer_instance

theorem RecordOk.plain {initial : Bool} {r : Record} (h : RecordOk initial r)
    (plain : r.protected = false) : PlainRecordOk initial ⟨r.kind, r.version, r.fragment⟩ :=
  (by simpa [RecordOk, plain] using h : _ ∧ _).2

def Record.messages (r : Record) : Option (List Handshake) :=
  if r.kind == ContentType.handshake then handshakes r.fragment else some []

def LayoutOk (r : Record) (messages : List Handshake) : Prop :=
  r.kind = ContentType.handshake →
    r.fragment = messages.flatMap handshakeG.enc ∧
    ∀ m ∈ messages.dropLast, ¬ MustEndRecord m.msgType

instance (r : Record) (msgs : List Handshake) : Decidable (LayoutOk r msgs) := by
  unfold LayoutOk
  infer_instance

def allEvents (rs : List Record) : Option (List HandshakeEvent) :=
  rs.flatMapM fun r => do
    let msgs ← r.messages
    msgs.mapM fun m => (decodeBody m).map fun body => ⟨r.fromServer, body⟩

def senderFinished (prior : List Record) (fromServer : Bool) : Prop :=
  ∃ r ∈ prior, r.fromServer = fromServer ∧
    ∃ m ∈ r.messages.getD [], m.msgType = HsType.finished

instance (rs : List Record) (b : Bool) : Decidable (senderFinished rs b) := by
  unfold senderFinished
  infer_instance

def serverHelloSeen (prior : List Record) : Prop :=
  ∃ r ∈ prior, r.fromServer = true ∧ ∃ m ∈ r.messages.getD [], m.msgType = HsType.serverHello

instance (rs : List Record) : Decidable (serverHelloSeen rs) := by
  unfold serverHelloSeen
  infer_instance

def RecordPhaseOk (prior : List Record) (r : Record) : Prop :=
  (r.kind = ContentType.applicationData → senderFinished prior r.fromServer) ∧
  (r.kind = ContentType.handshake → (r.protected = true ↔ serverHelloSeen prior)) ∧
  (r.kind = ContentType.changeCipherSpec → prior ≠ [] ∧ ¬ senderFinished prior r.fromServer)

instance (rs : List Record) (r : Record) : Decidable (RecordPhaseOk rs r) := by
  unfold RecordPhaseOk
  infer_instance

def RecordsOk (prior : List Record) : List Record → Prop
  | [] => True
  | r :: rest => RecordOk prior.isEmpty r ∧
    (r.messages.isSome = true ∧ LayoutOk r (r.messages.getD [])) ∧
    RecordPhaseOk prior r ∧ RecordsOk (prior ++ [r]) rest

instance decRecordsOk (rs : List Record) : (xs : List Record) → Decidable (RecordsOk rs xs)
  | [] => isTrue trivial
  | r :: rest =>
    have := decRecordsOk (rs ++ [r]) rest
    inferInstanceAs (Decidable (RecordOk rs.isEmpty r ∧
      (r.messages.isSome = true ∧ LayoutOk r (r.messages.getD [])) ∧
      RecordPhaseOk rs r ∧ RecordsOk (rs ++ [r]) rest))

def WireHistoryOk (rs : List Record) : Prop :=
  (allEvents rs).isSome = true ∧ HandshakeOk ((allEvents rs).getD [])

instance (rs : List Record) : Decidable (WireHistoryOk rs) := by
  unfold WireHistoryOk
  infer_instance

/-- Closing-alert clause of `Tls.TraceOk` (RFC 8446 section 6.1),
specialized to the outgoing wire trace of a normal transport close.
The observation has no local fatal-error event. -/
def closeAlert (r : Record) : Prop :=
  r.kind = ContentType.alert ∧
    (r.fragment.getD 1 0 = Alert.closeNotify ∨ Alert.IsError (r.fragment.getD 1 0))

instance (r : Record) : Decidable (closeAlert r) := by
  unfold closeAlert
  infer_instance

def CloseOk (rs : List Record) (fromServer : Bool) : Prop :=
  ∃ r ∈ rs, r.fromServer = fromServer ∧ closeAlert r

instance (rs : List Record) (b : Bool) : Decidable (CloseOk rs b) := by
  unfold CloseOk
  infer_instance

def Conforms (rs : List Record) : Prop :=
  RecordsOk [] rs ∧ WireHistoryOk rs ∧ CloseOk rs false ∧ CloseOk rs true

instance (rs : List Record) : Decidable (Conforms rs) := by
  unfold Conforms
  infer_instance

theorem Conforms.history {rs : List Record} (h : Conforms rs) :
    ∃ s, HandshakeHistory ((allEvents rs).getD []) s ∧ s.stage = .connected :=
  h.2.1.2.sound

end TlsTrace
