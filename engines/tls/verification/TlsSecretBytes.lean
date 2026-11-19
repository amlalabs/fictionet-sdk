import TlsMachineFits

/-! # Check 1, the secrets: every secret the engine holds is one hash long

Spec done check 1 needs a byte bound over the whole state. This file bounds
the secret fields: the nine named secrets (`handshakeSecret` to
`resumptionMaster`) and the secrets of the four traffic keys. Each is an
HKDF-Extract or Derive-Secret output (RFC 8446 section 7.1) or a
`traffic_upd` expansion (section 7.2), so it is `Hash.length` octets
(`RecordServicesOk.hmacLength`, `expandLength`), at most 48 for the TLS 1.3
hashes (SHA-384, Appendix B.4), or it was erased to `[]`.
`reachable_secret_bytes`: 13 secrets of at most 48 octets each.

PSK and ticket secrets (`psk`, `tickets`) are bounded with the PSKs, not
here. -/

namespace TlsEngine

noncomputable section

/-- The longest TLS 1.3 hash output, SHA-384 (RFC 8446 Appendix B.4). -/
def secretLimit : Nat := 48

/-- The secrets the key schedule derives (RFC 8446 section 7.1), in the
order of `State`'s fields. -/
def derivedSecrets (c : State) : List Bytes :=
  [c.handshakeSecret, c.masterSecret, c.clientHandshakeSecret, c.serverHandshakeSecret,
    c.clientApplicationSecret, c.serverApplicationSecret, c.exporterMaster,
    c.earlyExporterMaster, c.resumptionMaster, c.read.secret, c.write.secret] ++
  (c.earlyRead.map (·.secret)).toList ++ (c.earlyWrite.map (·.secret)).toList

/-- Every derived secret is at most one hash long. -/
def SecretsFit (c : State) : Prop :=
  c.handshakeSecret.length ≤ secretLimit ∧ c.masterSecret.length ≤ secretLimit ∧
    c.clientHandshakeSecret.length ≤ secretLimit ∧ c.serverHandshakeSecret.length ≤ secretLimit ∧
    c.clientApplicationSecret.length ≤ secretLimit ∧
    c.serverApplicationSecret.length ≤ secretLimit ∧ c.exporterMaster.length ≤ secretLimit ∧
    c.earlyExporterMaster.length ≤ secretLimit ∧ c.resumptionMaster.length ≤ secretLimit ∧
    c.read.secret.length ≤ secretLimit ∧ c.write.secret.length ≤ secretLimit ∧
    (∀ t ∈ c.earlyRead, t.secret.length ≤ secretLimit) ∧
    (∀ t ∈ c.earlyWrite, t.secret.length ≤ secretLimit)

theorem derivedSecrets_length (c : State) : (derivedSecrets c).length ≤ 13 := by
  unfold derivedSecrets
  cases c.earlyRead <;> cases c.earlyWrite <;> simp

theorem SecretsFit.mem {c : State} (h : SecretsFit c) : ∀ s ∈ derivedSecrets c, s.length ≤ secretLimit := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  intro s mem
  simp only [derivedSecrets, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | mem) | mem
  all_goals first
    | assumption
    | (cases he : c.earlyRead <;> simp [he] at mem; subst mem; exact h12 _ he)
    | (cases he : c.earlyWrite <;> simp [he] at mem; subst mem; exact h13 _ he)

variable {w : Codec} {k : Crypto} {cfg : Config}

theorem SecretsFit.erase (c : State) : SecretsFit (erase c) := by
  simp [SecretsFit, TlsEngine.erase]

theorem SecretsFit.abort {c d : State} {a : UInt8} {effects : List Effect}
    (abort : Abort w k cfg c a d effects) : SecretsFit d := by
  rw [abort.erased]
  exact SecretsFit.erase _

theorem secretsFit_commit (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side) (m : Body)
    (p : Phase) : SecretsFit (commitMessage w k cfg c s m p) = SecretsFit (applyMessage w k cfg c s m) :=
  commitMessage_proj SecretsFit (fun _ _ => rfl) (fun _ _ _ => rfl) w k cfg c s m p

set_option maxHeartbeats 2000000 in
/-- Sections 7.1 and 7.2: a committed message stores only Derive-Secret,
HKDF-Extract and `traffic_upd` outputs, or erases a secret. -/
theorem SecretsFit.commit (services : RecordServicesOk w k) {c : State} {s : Side} {m : Body}
    {p : Phase} (h : SecretsFit c) : SecretsFit (commitMessage w k cfg c s m p) := by
  rw [secretsFit_commit]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  cases m <;> simp only [applyMessage, installEarly, installHandshake, installApplication,
    setTraffic, startResponse] <;> (repeat' split) <;>
    simp_all [SecretsFit, derive, expandLabel, extract, services.expandLength, services.hmacLength,
      HashAlg.length_le, secretLimit]

theorem secret_bump (t : Traffic) : (bump t).secret = t.secret := by
  unfold bump; split <;> rfl

theorem SecretsFit.bumpWrite {c : State} (kind : UInt8) (h : SecretsFit c) :
    SecretsFit (bumpWrite cfg c kind) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  unfold TlsEngine.bumpWrite
  split
  · refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, fun t mem => ?_⟩
    cases he : c.earlyWrite with
    | none => simp [he] at mem
    | some t0 =>
      simp only [he, Option.map_some, Option.mem_def, Option.some.injEq] at mem
      subst mem
      rw [secret_bump]
      exact h13 t0 he
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by rw [secret_bump]; exact h11, h12, h13⟩

theorem SecretsFit.bumpRead {c : State} (h : SecretsFit c) : SecretsFit (TlsEngine.bumpRead cfg c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  unfold TlsEngine.bumpRead
  split
  · refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun t mem => ?_, h13⟩
    cases he : c.earlyRead with
    | none => simp [he] at mem
    | some t0 =>
      simp only [he, Option.map_some, Option.mem_def, Option.some.injEq] at mem
      subst mem
      rw [secret_bump]
      exact h12 t0 he
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, by rw [secret_bump]; exact h10, h11, h12, h13⟩

theorem SecretsFit.sendRecord {c d : State} {kind : UInt8} {bytes wire : Bytes} (h : SecretsFit c)
    (sent : SendRecord w k cfg c kind bytes d wire) : SecretsFit d := by
  rcases sent.frame with rfl | rfl
  · exact h
  · exact h.bumpWrite kind

theorem SecretsFit.sendChunks {c d : State} {bytes : Bytes} {effects : List Effect}
    (h : SecretsFit c) (sent : SendChunks w k cfg c bytes d effects) : SecretsFit d := by
  induction sent with
  | done => exact h
  | more _ _ _ _ _ _ _ _ record _ ih => exact ih (h.sendRecord record)

theorem SecretsFit.emit {d d' : State} {effects emitted : List Effect} (h : SecretsFit d)
    (emit : Emit d effects d' emitted) : SecretsFit d' := by
  cases emit
  · exact h
  · exact h

theorem SecretsFit.consume (services : RecordServicesOk w k) {c d : State} {bytes : Bytes}
    {effects : List Effect} {work : Nat} (h : SecretsFit c)
    (consumed : Consume w k cfg c bytes d effects work) : SecretsFit d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c _ _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    obtain ⟨_, _, rfl⟩ := received.commit
    exact ih (h.commit services)
  | malformed _ _ _ _ _ _ _ _ abort => exact SecretsFit.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact SecretsFit.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact SecretsFit.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact SecretsFit.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact SecretsFit.abort abort

theorem SecretsFit.deliver (services : RecordServicesOk w k) {c d : State} {kind : UInt8}
    {bytes : Bytes} {effects : List Effect} (h : SecretsFit c)
    (delivered : Deliver w k cfg c kind bytes d effects) : SecretsFit d := by
  cases delivered
  case handshake => exact h.consume services ‹_›
  case fatal => exact SecretsFit.erase _
  case rejected => exact SecretsFit.abort ‹_›
  case canceledRejected => exact SecretsFit.abort ‹_›
  all_goals exact h

theorem SecretsFit.receiveRecord (services : RecordServicesOk w k) {c d : State}
    {r : TLSPlaintext} {effects : List Effect} (h : SecretsFit c)
    (received : ReceiveRecord w k cfg c r d effects) : SecretsFit d := by
  cases received
  case plain => exact h.deliver services ‹_›
  case encrypted =>
    have bumped : SecretsFit (TlsEngine.bumpRead cfg { c with earlySkipEnded := true }) := by
      exact SecretsFit.bumpRead (c := { c with earlySkipEnded := true }) h
    exact bumped.deliver services ‹_›
  case badHeader => exact SecretsFit.abort ‹_›
  case badMac => exact SecretsFit.abort ‹_›
  case badInner => exact SecretsFit.abort ‹_›
  case skipExceeded => exact SecretsFit.abort ‹_›
  case exhausted => exact SecretsFit.abort ‹_›
  all_goals exact h

theorem SecretsFit.localFlight (services : RecordServicesOk w k) {c d : State}
    {messages : List Body} {effects : List Effect} (h : SecretsFit c)
    (flight : LocalFlight w k cfg c messages d effects) : SecretsFit d := by
  induction flight with
  | last => exact h.commit services
  | more _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (h.commit services)

theorem SecretsFit.sentFlight {c planned sent : State} (hp : SecretsFit planned)
    (hs : SecretsFit sent) : SecretsFit (sentFlight c planned sent) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, s11, -, s13⟩ := hs
  refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, ?_, p12, fun t mem => ?_⟩
  · show (if planned.write.epoch = c.write.epoch then sent.write else planned.write).secret.length ≤
      secretLimit
    split
    · exact s11
    · exact p11
  · have mem' : (if planned.earlyWrite.isSome then
        (if c.earlyWrite.isSome then sent.earlyWrite else planned.earlyWrite) else none) = some t :=
      Option.mem_def.mp mem
    split at mem'
    · split at mem'
      · exact s13 t mem'
      · exact p13 t mem'
    · cases mem'

/-- Every step keeps every secret at most one hash long. -/
theorem SecretsFit.step (services : RecordServicesOk w k) {c d : State} {input : Input}
    {effects : List Effect} (h : SecretsFit c) (step : Step w k cfg c input d effects) :
    SecretsFit d := by
  cases step
  case receive => exact h.receiveRecord services ‹_›
  case malformedRecord => exact SecretsFit.abort ‹_›
  case send =>
    rename_i chunks _ _ emit
    exact ((h.sendChunks chunks).commit services).emit emit
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight chunks _ _ emit
    exact (SecretsFit.sentFlight (h.localFlight services flight) (h.sendChunks chunks)).emit emit
  case abortNegotiation => exact SecretsFit.abort ‹_›
  case invalidSelectedBinder => exact SecretsFit.abort ‹_›
  case invalidSelectedBinderFlight => exact SecretsFit.abort ‹_›
  case application => exact h.sendRecord ‹_›
  case earlyApplication =>
    have after := h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case close =>
    have after := h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancelClose =>
    have after := h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case cancel =>
    have after := h.sendRecord ‹SendRecord _ _ _ _ _ _ _ _›
    exact after
  case truncatedEnd => exact SecretsFit.erase _
  case transportFailure => exact SecretsFit.erase _
  case internalFailure => exact SecretsFit.abort ‹_›
  all_goals exact h

theorem reachable_secretsFit (supported : Supported w k cfg) {e : Endpoint}
    (reach : Reachable w k cfg e) : SecretsFit e.connection := by
  induction reach with
  | initial => simp [SecretsFit, initial]
  | step _ transition ih =>
    cases transition with
    | input c d pending effects value step _ => exact ih.step supported.recordServices step
    | drain => exact ih
    | empty => exact ih

/-- Spec done check 1, the secrets: a reachable state holds at most 13
secrets of at most 48 octets each (RFC 8446 sections 7.1 and 7.2). -/
theorem reachable_secret_bytes (supported : Supported w k cfg) {e : Endpoint}
    (reach : Reachable w k cfg e) :
    ((derivedSecrets e.connection).map List.length).sum ≤ 13 * secretLimit := by
  have fit := reachable_secretsFit supported reach
  have count := derivedSecrets_length e.connection
  have sum : ((derivedSecrets e.connection).map List.length).sum ≤
      (derivedSecrets e.connection).length * secretLimit := by
    have := List.sum_le_length_nsmul ((derivedSecrets e.connection).map List.length) secretLimit
      (fun n mem => by
        obtain ⟨s, smem, rfl⟩ := List.mem_map.mp mem
        exact fit.mem s smem)
    simpa using this
  exact Nat.le_trans sum (Nat.mul_le_mul_right _ count)

#print axioms reachable_secret_bytes

end

end TlsEngine
