import TlsRunKeys

/-! # Accepted early data: the client's alert key

RFC 8446 section 6: an alert is protected "as specified by the current
connection state". Appendix A.1 asks a client to rekey to the handshake key
"if possible" before an alert after the ServerHello. Once the server has
accepted 0-RTT it reads under the early key until EndOfEarlyData
(Appendix A.2, section 4.2.10), and the client sends EndOfEarlyData only
after the server's Finished (section 4.5), so in that window a client alert
stays under the early key. The protocol's `Tls.ClientAlertKey` says so:
after a ServerHello and an accepting EncryptedExtensions, with no retry and
no EndOfEarlyData sent, a client alert under the handshake key is not
`RecordKeyOk`, and one under the early key is. -/

namespace TlsEngine

namespace EarlyDataExample

/-- A client trace: its first ClientHello, then the ServerHello and an
EncryptedExtensions that accepts early data, then an alert. -/
def acceptTrace (key : Tls.TrafficKey) (w0 w1 : Bytes) : List Tls.SendEv :=
  [.record .plaintext (.handshake [.msg Tls.HsType.clientHello]) w0, .recvServerHello,
    .recvEncryptedExtensions true, .record key .alert w1]

theorem happened_iff (key : Tls.TrafficKey) (w0 w1 : Bytes) (e : Tls.SendEv) :
    Tls.HappenedBefore (acceptTrace key w0 w1) 3 e ↔
      e = .record .plaintext (.handshake [.msg Tls.HsType.clientHello]) w0 ∨
        e = .recvServerHello ∨ e = .recvEncryptedExtensions true := by
  constructor
  · rintro ⟨i, lt, at_⟩
    match i, lt with
    | 0, _ => exact Or.inl (by simpa [acceptTrace] using at_.symm)
    | 1, _ => exact Or.inr (Or.inl (by simpa [acceptTrace] using at_.symm))
    | 2, _ => exact Or.inr (Or.inr (by simpa [acceptTrace] using at_.symm))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩

theorem not_sent_before (key : Tls.TrafficKey) (w0 w1 : Bytes) (m : Tls.HsKind)
    (other : m ≠ .msg Tls.HsType.clientHello) :
    ¬ Tls.SentBefore (acceptTrace key w0 w1) 3 m := by
  rintro ⟨i, e, lt, at_, ⟨key', ms, wire, rfl, mem⟩⟩
  match i, lt with
  | 0, _ =>
    simp only [acceptTrace, List.getElem?_cons_zero, Option.some.injEq] at at_
    cases at_
    simp only [List.mem_singleton] at mem
    exact other mem
  | 1, _ => simp [acceptTrace] at at_
  | 2, _ => simp [acceptTrace] at at_

/-- Section 6, Appendices A.1 and A.2: in the accepted early-data window a
client alert under the handshake key breaks `RecordKeyOk`. -/
theorem handshake_alert_not_ok (w0 w1 : Bytes) :
    ¬ Tls.RecordKeyOk false true (acceptTrace .handshake w0 w1) 3 .handshake .alert := by
  have fin := not_sent_before .handshake w0 w1 (.msg Tls.HsType.finished) (by decide)
  have eoed := not_sent_before .handshake w0 w1 (.msg Tls.HsType.endOfEarlyData) (by decide)
  have retry : ¬ Tls.HappenedBefore (acceptTrace .handshake w0 w1) 3 .recvRetry := by
    rw [happened_iff]; simp
  have accepted : Tls.HappenedBefore (acceptTrace .handshake w0 w1) 3 (.recvEncryptedExtensions true) := by
    rw [happened_iff]; simp
  simp only [Tls.RecordKeyOk, Tls.ClientAlertKey]
  rintro (⟨f, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩)
  · exact fin f
  · cases h
  · rcases h with ⟨nh, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact nh (by rw [happened_iff]; simp)
    · rcases h with h | h | h | h
      · cases h
      · exact retry h
      · exact eoed h
      · exact h accepted
    · cases h

/-- The same alert under the early key is `RecordKeyOk`. -/
theorem early_alert_ok (w0 w1 : Bytes) :
    Tls.RecordKeyOk false true (acceptTrace .early w0 w1) 3 .early .alert := by
  have fin := not_sent_before .early w0 w1 (.msg Tls.HsType.finished) (by decide)
  have eoed := not_sent_before .early w0 w1 (.msg Tls.HsType.endOfEarlyData) (by decide)
  simp only [Tls.RecordKeyOk, Tls.ClientAlertKey]
  refine Or.inr (Or.inr ⟨fin, trivial, Or.inr (Or.inr ⟨?_, trivial, trivial, ?_, eoed, ?_⟩)⟩)
  · rw [happened_iff]; simp
  · rw [happened_iff]; simp
  · rw [happened_iff]; simp

#print axioms handshake_alert_not_ok
#print axioms early_alert_ok

end EarlyDataExample

end TlsEngine
