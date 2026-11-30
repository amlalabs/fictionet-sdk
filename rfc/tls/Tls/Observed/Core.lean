import Tls.Spec.ProtoSpec

section

/-!
# TLS 1.3 as deployed: the RFC relation with named relaxations

Real servers and clients depart from RFC 8446 in a few places
(`OBSERVED.md` lists each one, with the implementation, the behavior, the
RFC sentence and the traces). A model of such a peer needs those departures
allowed, and nothing else. This file states them as named relaxations of the
protocol's own relations: `ObservedOk allowed` is the RFC relation with
exactly the clauses of the relaxations in `allowed` weakened, and
`ObservedOk []` is the RFC relation (`traceObservedOk_nil`,
`sentRecordsObservedOk_nil`).

The protocol spec never imports this file.
-/

namespace TlsObserved

open Tls

/- RFC text (verbatim):
RFC 8446 6.1:
   Each party MUST send a "close_notify" alert before closing its write
   side of the connection, unless it has already sent some error alert.

RFC 8446 6:
   TLS provides an Alert content type to indicate closure information
   and errors.  Like other messages, alert messages are encrypted as
   specified by the current connection state.

RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- A departure from RFC 8446 seen in real traffic. -/
inductive Relaxation where
  /- RFC text (verbatim):
  RFC 8446 6.1:
     Each party MUST send a "close_notify" alert before closing its write
     side of the connection, unless it has already sent some error alert.
  -/
  /-- RFC 8446 6.1: "Each party MUST send a "close_notify" alert before
  closing its write side of the connection, unless it has already sent some
  error alert." The peer closes its write side without either. -/
  | closeWithoutNotify
  /- RFC text (verbatim):
  RFC 8446 6:
     TLS provides an Alert content type to indicate closure information
     and errors.  Like other messages, alert messages are encrypted as
     specified by the current connection state.

  RFC 8446 Appendix A.1:
     Note that with the transitions as shown above, clients may send
     alerts that derive from post-ServerHello messages in the clear or
     with the early data keys.  If clients need to send such alerts, they
     SHOULD first rekey to the handshake keys if possible.
  -/
  /-- RFC 8446 6: "alert messages are encrypted as specified by the current
  connection state." A client alert sent after the ServerHello and before
  the client's Finished goes out unprotected instead of under the client's
  handshake key. -/
  | plaintextHandshakeAlert
  deriving DecidableEq, Repr

/-! ## Connection events (`Tls.TraceOk`) -/

/- RFC text (verbatim):
RFC 8446 6.1:
   Each party MUST send a "close_notify" alert before closing its write
   side of the connection, unless it has already sent some error alert.
-/
/-- `Tls.TraceOk` with the §6.1 closing clause dropped when
`closeWithoutNotify` is allowed. Every other clause is `TraceOk`'s, word for
word (`traceObservedOk_nil` checks it). -/
def TraceObservedOk (allowed : List Relaxation) (earlyDataOffered : Bool)
    (maxEarlyData : Option UInt32) (tr : List Ev) : Prop :=
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.sendAlert a) → Alert.IsError a.description →
    ∀ e : Ev, tr[j]? = some e → e = .closeWrite) ∧
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.recvAlert a) → Alert.IsError a.description →
    ∀ e : Ev, tr[j]? = some e → e = .closeWrite) ∧
  (∀ (i j : Nat) (a : AlertMsg), i < j → tr[i]? = some (.sendAlert a) → a.description = Alert.closeNotify →
    ∀ e : Ev, tr[j]? = some e → ¬ e.IsSend) ∧
  -- The clause `closeWithoutNotify` relaxes.
  (Relaxation.closeWithoutNotify ∉ allowed →
    ∀ j : Nat, tr[j]? = some .closeWrite →
    (∃ i, i < j ∧ tr[i]? = some .fatalError) ∨
    ∃ i a, i < j ∧
      ((tr[i]? = some (.sendAlert a) ∧
        (a.description = Alert.closeNotify ∨ Alert.IsError a.description)) ∨
       (tr[i]? = some (.recvAlert a) ∧ Alert.IsError a.description))) ∧
  (∀ (i j : Nat), i < j → tr[i]? = some .fatalError → ∀ e : Ev, tr[j]? = some e →
    e = .closeWrite ∨ ∃ a, e = .sendAlert a ∧ Alert.IsError a.description) ∧
  (∀ (i j receivedAt : Nat) (a : AlertMsg), i < j →
    tr[i]? = some (.recvAlert a) → Alert.IsClosure a.description →
    tr[j]? = some (.deliver receivedAt) → receivedAt < i) ∧
  (∀ (j receivedAt : Nat), tr[j]? = some (.deliver receivedAt) →
    receivedAt < j ∧ tr[receivedAt]? = some .recvApplicationData) ∧
  (∀ (i : Nat) (a : AlertMsg), tr[i]? = some (.sendAlert a) → AlertSendOk a) ∧
  (∀ (j len : Nat), tr[j]? = some (.sendApplicationData len) →
    (∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.finished none)) ∨
    (earlyDataOffered = true ∧
      (∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.clientHello none)) ∧
      (∀ i, i < j → tr[i]? ≠ some (.sendHandshake HsType.endOfEarlyData none)) ∧
      (∀ i, i < j → tr[i]? ≠ some (.recvHandshake HsType.finished none)) ∧
      (∀ i, i < j → tr[i]? ≠ some .recvRetry))) ∧
  (∀ m : UInt32, maxEarlyData = some m → earlyAppDataBytes tr ≤ m.toNat) ∧
  (∀ (j : Nat) (r : Option UInt8), tr[j]? = some (.sendHandshake HsType.keyUpdate r) →
    ∃ i, i < j ∧ tr[i]? = some (.sendHandshake HsType.finished none)) ∧
  (∀ i j : Nat, i < j →
    tr[i]? = some (.recvHandshake HsType.keyUpdate (some KeyUpdateRequest.updateRequested)) →
    ∀ len, tr[j]? = some (.sendApplicationData len) →
    ∃ k, i < k ∧ k < j ∧
      tr[k]? = some (.sendHandshake HsType.keyUpdate (some KeyUpdateRequest.updateNotRequested))) ∧
  (∀ (i : Nat) (t r : UInt8), tr[i]? = some (.sendHandshake t (some r)) → t = HsType.keyUpdate ∧
    (r = KeyUpdateRequest.updateNotRequested ∨ r = KeyUpdateRequest.updateRequested)) ∧
  (∀ i : Nat, tr[i]? = some (.sendHandshake HsType.keyUpdate none) → False)

theorem traceObservedOk_nil (earlyDataOffered : Bool) (maxEarlyData : Option UInt32)
    (tr : List Ev) :
    TraceObservedOk [] earlyDataOffered maxEarlyData tr ↔ TraceOk earlyDataOffered maxEarlyData tr := by
  simp only [TraceObservedOk, TraceOk, List.not_mem_nil, not_false_eq_true, forall_const]

/-- Allowing more relaxations accepts more traces. -/
theorem TraceObservedOk.mono {allowed more : List Relaxation} (sub : allowed ⊆ more)
    {earlyDataOffered : Bool} {maxEarlyData : Option UInt32} {tr : List Ev}
    (h : TraceObservedOk allowed earlyDataOffered maxEarlyData tr) :
    TraceObservedOk more earlyDataOffered maxEarlyData tr := by
  obtain ⟨c1, c2, c3, c4, rest⟩ := h
  exact ⟨c1, c2, c3, fun notMore => c4 fun mem => notMore (sub mem), rest⟩

/-! ## Sent records (`Tls.SentRecordsWitnessOk`) -/

/- RFC text (verbatim):
RFC 8446 6:
   TLS provides an Alert content type to indicate closure information
   and errors.  Like other messages, alert messages are encrypted as
   specified by the current connection state.

RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- A client alert written before the client's Finished, unprotected:
what `plaintextHandshakeAlert` allows besides `Tls.RecordKeyOk`. -/
def PlaintextHandshakeAlert (fromServer : Bool) (tr : List SendEv) (j : Nat)
    (key : TrafficKey) (c : RecContent) : Prop :=
  fromServer = false ∧ c = .alert ∧ key = .plaintext ∧
    ¬ SentBefore tr j (.msg HsType.finished)

/- RFC text (verbatim):
RFC 8446 6:
   TLS provides an Alert content type to indicate closure information
   and errors.  Like other messages, alert messages are encrypted as
   specified by the current connection state.

RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- `Tls.RecordKeyOk`, and with `plaintextHandshakeAlert` allowed also an
unprotected client alert before the client's Finished. -/
def RecordKeyObservedOk (allowed : List Relaxation) (fromServer earlyOffered : Bool)
    (tr : List SendEv) (j : Nat) (key : TrafficKey) (c : RecContent) : Prop :=
  RecordKeyOk fromServer earlyOffered tr j key c ∨
  (Relaxation.plaintextHandshakeAlert ∈ allowed ∧ PlaintextHandshakeAlert fromServer tr j key c)

theorem recordKeyObservedOk_nil (fromServer earlyOffered : Bool) (tr : List SendEv) (j : Nat)
    (key : TrafficKey) (c : RecContent) :
    RecordKeyObservedOk [] fromServer earlyOffered tr j key c ↔
      RecordKeyOk fromServer earlyOffered tr j key c := by
  simp [RecordKeyObservedOk]

/- RFC text (verbatim):
RFC 8446 6:
   TLS provides an Alert content type to indicate closure information
   and errors.  Like other messages, alert messages are encrypted as
   specified by the current connection state.

RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- `Tls.SentRecordsWitnessOk` with `RecordKeyObservedOk` for the key rule.
Every other clause is `SentRecordsWitnessOk`'s (`sentRecordsObservedOk_nil`
checks it). -/
def SentRecordsObservedOk (allowed : List Relaxation) (fromServer earlyOffered : Bool)
    (aead : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (tr : List SendEv) (content : Nat → Bytes) (msgs : List Handshake) : Prop :=
  SentHandshakeLayout tr content msgs ∧
  ∀ j key c wire, tr[j]? = some (.record key c wire) →
    RecordKeyObservedOk allowed fromServer earlyOffered (completedSendTrace tr content msgs) j key c ∧
    (c.ctype = ContentType.alert → ∃ alert,
      alertG.Parses (content j) alert ∧ AlertSendOk alert) ∧
    (key = .plaintext →
      ∃ (r : TLSPlaintext) (initialClientHello : Bool), tlsPlaintextG.Parses wire r ∧
        r.ctype = c.ctype ∧ r.fragment = content j ∧
        (initialClientHello = true ↔
          fromServer = false ∧ ∃ m, msgs.head? = some m ∧ m.msgType = HsType.clientHello ∧
            (sentHandshakeBytes tr content j).length < (handshakeG.enc m).length ∧
            ∃ ms, c = .handshake ms) ∧
        PlainRecordOk initialClientHello r) ∧
    (key ≠ .plaintext →
      ∃ r padding, tlsCiphertextG.Parses wire r ∧
        ProtectedRecordOk (aead key) (iv key) (seqBefore tr j key) (content j) c.ctype padding r)

theorem sentRecordsObservedOk_nil (fromServer earlyOffered : Bool)
    (aead : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (tr : List SendEv) (content : Nat → Bytes) (msgs : List Handshake) :
    SentRecordsObservedOk [] fromServer earlyOffered aead iv tr content msgs ↔
      SentRecordsWitnessOk fromServer earlyOffered aead iv tr content msgs := by
  simp only [SentRecordsObservedOk, SentRecordsWitnessOk, recordKeyObservedOk_nil]

end TlsObserved

end
