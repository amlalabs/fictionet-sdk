import TlsTrace.History

namespace TlsTrace
open Tls

/-- Authenticated record observation. Application payloads are projected to
lengths. Handshake and alert fragments retain their observed octets. `tag`
is the AEAD tag length of the negotiated cipher suite (RFC 8446 B.4: 8 for
TLS_AES_128_CCM_8_SHA256, else 16). `unopened` marks a protected record the
capture could not open, because the client never derived its key. -/
structure Record where
  fromServer : Bool
  header : Bytes
  kind : UInt8
  fragment : Bytes
  applicationLength : Nat := 0
  padding : Nat := 0
  tag : Nat := 16
  unopened : Bool := false

def Record.length (r : Record) : Nat :=
  if r.kind == ContentType.applicationData then r.applicationLength else r.fragment.length

def Record.protected (r : Record) : Bool := r.header.head? == some ContentType.applicationData

def headerBytes (kind : UInt8) (version : UInt16) (length : Nat) : Bytes :=
  u8 kind ++ u16 version ++ be 2 length

def Record.version (r : Record) : UInt16 :=
  UInt16.ofNat ((r.header.getD 1 0).toNat * 256 + (r.header.getD 2 0).toNat)

/-- RFC 8446 sections 5.1, 5.2 and 5.4. The protected case checks the
observable shape for the record's tag length. AEAD authentication is
provided by the capture decoder. A record that could not be opened cannot be
checked, so it does not conform. -/
def RecordOk (initial : Bool) (r : Record) : Prop :=
  if r.unopened then False
  else if r.protected then
    r.header = headerBytes ContentType.applicationData Version.tls12
      (r.length + 1 + r.tag + r.padding) ∧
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
  split
  · infer_instance
  · split <;> infer_instance

theorem RecordOk.plain {initial : Bool} {r : Record} (h : RecordOk initial r)
    (plain : r.protected = false) : PlainRecordOk initial ⟨r.kind, r.version, r.fragment⟩ := by
  unfold RecordOk at h
  split at h
  · exact h.elim
  · simp only [plain, Bool.false_eq_true, ↓reduceIte] at h
    exact h.2

/-- The whole handshake messages at the start of a sender's handshake octets,
and the octets of a message not yet complete. A message may span records
(RFC 8446 5.1: handshake messages "MAY be ... fragmented across several
records"). -/
def splitHandshakes : Nat → Bytes → List Handshake × Bytes
  | 0, bs => ([], bs)
  | n + 1, bs =>
    match bs with
    | t :: a :: b :: c :: rest =>
      let len := a.toNat * 65536 + b.toNat * 256 + c.toNat
      if len ≤ rest.length then
        let tail := splitHandshakes n (rest.drop len)
        (⟨t, rest.take len⟩ :: tail.1, tail.2)
      else ([], bs)
    | _ => ([], bs)

def cutHandshakes (bs : Bytes) : List Handshake × Bytes := splitHandshakes bs.length bs

/-- The octets of an unfinished handshake message the sender has sent in
`prior`. -/
def pendingOf (prior : List Record) (fromServer : Bool) : Bytes :=
  prior.foldl (fun acc r =>
    if r.fromServer == fromServer && r.kind == ContentType.handshake then
      (cutHandshakes (acc ++ r.fragment)).2
    else acc) []

/-- The handshake messages a record completes, after the sender's `prior`. -/
def Record.messagesAt (prior : List Record) (r : Record) : List Handshake :=
  if r.kind == ContentType.handshake then
    (cutHandshakes (pendingOf prior r.fromServer ++ r.fragment)).1
  else []

/-- RFC 8446 5.1: "Handshake messages MUST NOT be interleaved with other
record types", and a message that can immediately precede a key change ends
its record (`MustEndRecord`), as in `FragmentationOk`. -/
def LayoutOk (prior : List Record) (r : Record) : Prop :=
  if r.kind = ContentType.handshake then
    let cut := cutHandshakes (pendingOf prior r.fromServer ++ r.fragment)
    (∀ m ∈ cut.1.dropLast, ¬ MustEndRecord m.msgType) ∧
    (∀ m ∈ cut.1.getLast?, MustEndRecord m.msgType → cut.2 = [])
  else pendingOf prior r.fromServer = []

instance (prior : List Record) (r : Record) : Decidable (LayoutOk prior r) := by
  unfold LayoutOk
  split <;> infer_instance

/-- Each record with the handshake messages it completes. -/
def tagged (prior : List Record) : List Record → List (Record × List Handshake)
  | [] => []
  | r :: rest => (r, r.messagesAt prior) :: tagged (prior ++ [r]) rest

def allEvents (rs : List Record) : Option (List HandshakeEvent) :=
  (tagged [] rs).flatMapM fun (r, msgs) =>
    msgs.mapM fun m => (decodeBody m).map fun body => ⟨r.fromServer, body⟩

/-- No handshake message is left unfinished at the end. -/
def DrainedOk (rs : List Record) : Prop := pendingOf rs false = [] ∧ pendingOf rs true = []

instance (rs : List Record) : Decidable (DrainedOk rs) := by
  unfold DrainedOk
  infer_instance

def senderFinished (prior : List Record) (fromServer : Bool) : Prop :=
  ∃ p ∈ tagged [] prior, p.1.fromServer = fromServer ∧
    ∃ m ∈ p.2, m.msgType = HsType.finished

instance (rs : List Record) (b : Bool) : Decidable (senderFinished rs b) := by
  unfold senderFinished
  infer_instance

/-- A ServerHello that is not a HelloRetryRequest was sent: handshake keys are
in use from then on (RFC 8446 2, 4.1.4: a HelloRetryRequest is followed by a
second ClientHello in the clear). The random follows `legacy_version`. -/
def serverHelloSeen (prior : List Record) : Prop :=
  ∃ p ∈ tagged [] prior, p.1.fromServer = true ∧ ∃ m ∈ p.2,
    m.msgType = HsType.serverHello ∧ (m.body.drop 2).take 32 ≠ helloRetryRequestRandom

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
  | r :: rest => RecordOk prior.isEmpty r ∧ LayoutOk prior r ∧
    RecordPhaseOk prior r ∧ RecordsOk (prior ++ [r]) rest

instance decRecordsOk (rs : List Record) : (xs : List Record) → Decidable (RecordsOk rs xs)
  | [] => isTrue trivial
  | r :: rest =>
    have := decRecordsOk (rs ++ [r]) rest
    inferInstanceAs (Decidable (RecordOk rs.isEmpty r ∧ LayoutOk rs r ∧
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
  RecordsOk [] rs ∧ WireHistoryOk rs ∧ CloseOk rs false ∧ CloseOk rs true ∧ DrainedOk rs

instance (rs : List Record) : Decidable (Conforms rs) := by
  unfold Conforms
  infer_instance

theorem Conforms.history {rs : List Record} (h : Conforms rs) :
    ∃ s, HandshakeHistory ((allEvents rs).getD []) s ∧ s.stage = .connected :=
  h.2.1.2.sound

end TlsTrace
