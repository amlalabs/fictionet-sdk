import TlsRecordRefinement
import TlsReceivePoint

/-! # The traffic keys of a run, by their protocol names

`Tls.ConnectionRunOk` takes the record protection of a connection as
functions of the protocol's key names (`Tls.TrafficKey`): `ReadCrypto` for
the peer's keys this endpoint reads with, and an AEAD and write IV for each
of its own keys (RFC 8446 sections 2, 5.2, 5.3 and 7.3). The engine holds
keys as `Traffic` values. Its `Epoch.application` carries a tag that
alternates on each key change, not a generation number (TlsEngineSpec.lean,
`Epoch`), so generation `n` of `[sender]_application_traffic_secret_N` is
resolved by counting that direction's KeyUpdates in the run's log
(`Tls.historyKeyUpdates`, RFC 8446 section 4.6.3).

For each key name, `LabeledRun.readHolder` and `LabeledRun.writeHolder`
pick the first state at or before step `n` that holds a key of that name,
and the run-level functions are the engine's own record functions at that
state (`keyBytes`, `nonce`, `trafficSuite`, `expandLabel` with the "iv"
label). Keys of a name nobody held get no decryption and an all-zero IV of
a valid length.

Both directions use the key's own suite, `trafficSuite` (the PSK's suite
for the early key, RFC 8446 sections 4.2.10 and 7.3). The engine's sender
does too (`SendRecord.encrypted`). Its receiver opens every record with
the connection suite `c.suite` (`ReceiveRecord.encrypted`); for early
records the two agree only because accepting early data requires the
selected suite to be the PSK's (`EarlyParameters`, `p.suite = c.suite`).
The early key is installed at the ClientHello, before the server selects a
suite, so a state-by-state `c.suite` would change under a held key. -/

namespace TlsEngine

noncomputable section

open Classical

/-- RFC 8446 sections 2 and 4.6.3: the protocol name of a key the engine
holds, given the number of KeyUpdates its sender has sent. -/
def trafficName (t : Traffic) (updates : Nat) : Tls.TrafficKey :=
  match t.epoch with
  | .plaintext => .plaintext
  | .early => .early
  | .handshake => .handshake
  | .application _ => .application updates

/-- The peer keys a state reads with: the server's early read key, then the
ordinary read key (`readTraffic`, `alertFallback`). -/
def readKeys (c : State) : List Traffic := c.earlyRead.toList ++ [c.read]

/-- The own keys a state writes with: the client's early write key, then the
ordinary write key (`writeTraffic`, `recordTraffic`). -/
def writeKeys (c : State) : List Traffic := c.earlyWrite.toList ++ [c.write]

/-- The protected key of name `t` among `keys`, if one is held. -/
def heldTraffic (keys : List Traffic) (updates : Nat) (t : Tls.TrafficKey) : Option Traffic :=
  if t = .plaintext then none else keys.find? fun tr => trafficName tr updates == t

/-- A suite the engine never selects still needs valid nonce parameters. -/
def fallbackInfo : SuiteInfo := ⟨.sha256, 16, 12, 12, 16, 2⟩

/-- The suite information a key is used with. -/
def infoOf (k : Crypto) (suite : UInt16) : SuiteInfo := (k.suite suite).getD fallbackInfo

/-- The hash a key's expansions use (`keyBytes`, `nonce`). -/
def trafficHash (c : State) (t : Traffic) : HashAlg :=
  if t.epoch = .early then c.earlyHash else c.hash

/-- RFC 8446 section 7.3: a key's write_iv, as `nonce` derives it. -/
def trafficIv (w : Codec) (k : Crypto) (c : State) (t : Traffic) (info : SuiteInfo) : Bytes :=
  expandLabel w k (trafficHash c t) t.secret (text "iv") [] (Tls.ivLength info.nonceMin)

theorem nonce_eq (w : Codec) (k : Crypto) (c : State) (t : Traffic) (info : SuiteInfo) :
    nonce w k c t info = Tls.recordNonce (trafficIv w k c t info) t.sequence := rfl

section Run

variable {w : Codec} {k : Crypto} {cfg : Config}

/-- KeyUpdates the peer sent before step `m`. -/
def LabeledRun.peerUpdates (r : LabeledRun w k cfg) (m : Nat) : Nat :=
  Tls.historyKeyUpdates (!fromServerOf cfg) (hist (r.trace m))

/-- KeyUpdates this endpoint sent before step `m`. -/
def LabeledRun.ownUpdates (r : LabeledRun w k cfg) (m : Nat) : Nat :=
  Tls.historyKeyUpdates (fromServerOf cfg) (hist (r.trace m))

/-- The peer key of name `t` the state before step `m` reads with. -/
def LabeledRun.readAt (r : LabeledRun w k cfg) (m : Nat) (t : Tls.TrafficKey) : Option Traffic :=
  heldTraffic (readKeys (r.states m)) (r.peerUpdates m) t

/-- The own key of name `t` the state before step `m` writes with. -/
def LabeledRun.writeAt (r : LabeledRun w k cfg) (m : Nat) (t : Tls.TrafficKey) : Option Traffic :=
  heldTraffic (writeKeys (r.states m)) (r.ownUpdates m) t

/-- The first step at or before `n` whose state reads with a key of name `t`. -/
def LabeledRun.readStep (r : LabeledRun w k cfg) (n : Nat) (t : Tls.TrafficKey) : Option Nat :=
  if h : ∃ m, m ≤ n ∧ (r.readAt m t).isSome then some (Nat.find h) else none

/-- The first step at or before `n` whose state writes with a key of name `t`. -/
def LabeledRun.writeStep (r : LabeledRun w k cfg) (n : Nat) (t : Tls.TrafficKey) : Option Nat :=
  if h : ∃ m, m ≤ n ∧ (r.writeAt m t).isSome then some (Nat.find h) else none

/-- The state and key that define the run's peer key of name `t`. -/
def LabeledRun.readHolder (r : LabeledRun w k cfg) (n : Nat) (t : Tls.TrafficKey) :
    Option (State × Traffic) :=
  (r.readStep n t).bind fun m => (r.readAt m t).map fun tr => (r.states m, tr)

/-- The state and key that define the run's own key of name `t`. -/
def LabeledRun.writeHolder (r : LabeledRun w k cfg) (n : Nat) (t : Tls.TrafficKey) :
    Option (State × Traffic) :=
  (r.writeStep n t).bind fun m => (r.writeAt m t).map fun tr => (r.states m, tr)

/-- The suite information of the run's peer key `t`: the key's own suite
(`trafficSuite`, the PSK's suite for the early key, RFC 8446 section 4.2.10). -/
def LabeledRun.readInfo (r : LabeledRun w k cfg) (n : Nat) (t : Tls.TrafficKey) : SuiteInfo :=
  ((r.readHolder n t).map fun p => infoOf k (trafficSuite p.1 p.2)).getD fallbackInfo

/-- The suite information of the run's own key `t`; the engine seals with
`trafficSuite` (`SendRecord.encrypted`). -/
def LabeledRun.writeInfo (r : LabeledRun w k cfg) (n : Nat) (t : Tls.TrafficKey) : SuiteInfo :=
  ((r.writeHolder n t).map fun p => infoOf k (trafficSuite p.1 p.2)).getD fallbackInfo

theorem fallbackInfo_nonce : Tls.AeadNonceParametersOk fallbackInfo.nonceMin fallbackInfo.nonceMax := by
  simp only [Tls.AeadNonceParametersOk, Tls.ivLength, fallbackInfo]
  omega

theorem infoOf_nonce (services : RecordServicesOk w k) (suite : UInt16) :
    Tls.AeadNonceParametersOk (infoOf k suite).nonceMin (infoOf k suite).nonceMax := by
  unfold infoOf
  cases h : k.suite suite with
  | none => exact fallbackInfo_nonce
  | some info => exact services.nonceParameters _ info h

/-- RFC 8446 sections 5.2, 5.3 and 7.3: the run's read crypto. Key `t`
decrypts as the engine opens records at the first state holding `t`, under
that key's write_iv. -/
def LabeledRun.readCrypto (r : LabeledRun w k cfg) (n : Nat) : Tls.ReadCrypto where
  decrypt t nonce additional ciphertext :=
    (r.readHolder n t).bind fun p => (k.suite (trafficSuite p.1 p.2)).bind fun info =>
      k.aeadOpen (trafficSuite p.1 p.2) (keyBytes w k p.1 p.2 info) nonce additional ciphertext
  iv t := match r.readHolder n t with
    | some p => trafficIv w k p.1 p.2 (r.readInfo n t)
    | none => List.replicate (Tls.ivLength (r.readInfo n t).nonceMin) 0
  nonceMin t := (r.readInfo n t).nonceMin
  nonceMax t := (r.readInfo n t).nonceMax
  nonceParameters t _ := by
    unfold LabeledRun.readInfo
    cases (r.readHolder n t) with
    | none => exact fallbackInfo_nonce
    | some p => exact infoOf_nonce r.supported.recordServices _
  ivSize t _ := by
    cases h : r.readHolder n t with
    | none => simp
    | some p => exact r.supported.recordServices.expandLength _ _ _ _

/-- RFC 8446 sections 5.2 and 7.3: the run's AEAD for its own key `t`, as
the engine seals at the first state holding `t`. -/
def LabeledRun.recordSeal (r : LabeledRun w k cfg) (n : Nat) :
    Tls.TrafficKey → Bytes → Bytes → Bytes → Bytes := fun t =>
  match r.writeHolder n t with
  | some p => k.aeadSeal (trafficSuite p.1 p.2) (keyBytes w k p.1 p.2 (r.writeInfo n t))
  | none => fun _ _ _ => []

/-- RFC 8446 section 7.3: the run's write_iv for its own key `t`. -/
def LabeledRun.recordIv (r : LabeledRun w k cfg) (n : Nat) (t : Tls.TrafficKey) : Bytes :=
  match r.writeHolder n t with
  | some p => trafficIv w k p.1 p.2 (r.writeInfo n t)
  | none => List.replicate (Tls.ivLength (r.writeInfo n t).nonceMin) 0

/-! ## Where the definitions come from -/

theorem heldTraffic_spec {keys : List Traffic} {updates : Nat} {t : Tls.TrafficKey} {tr : Traffic}
    (held : heldTraffic keys updates t = some tr) :
    t ≠ .plaintext ∧ tr ∈ keys ∧ trafficName tr updates = t := by
  unfold heldTraffic at held
  split at held
  · cases held
  · rename_i h
    have found := List.find?_some held
    exact ⟨h, List.mem_of_find?_eq_some held, by simpa using found⟩

theorem trafficName_plaintext {tr : Traffic} {updates : Nat}
    (h : trafficName tr updates ≠ .plaintext) : tr.epoch ≠ .plaintext := by
  intro e
  simp [trafficName, e] at h

/-- The run's peer key `t` is defined by the first state at or before `n`
holding a key of that name. -/
theorem LabeledRun.readHolder_spec (r : LabeledRun w k cfg) {n : Nat} {t : Tls.TrafficKey}
    {p : State × Traffic} (held : r.readHolder n t = some p) :
    ∃ m, m ≤ n ∧ p.1 = r.states m ∧ r.readAt m t = some p.2 ∧
      ∀ j, j < m → r.readAt j t = none := by
  unfold LabeledRun.readHolder LabeledRun.readStep at held
  split at held
  · rename_i h
    simp only [Option.bind_some, Option.map_eq_some_iff] at held
    obtain ⟨tr, at_, rfl⟩ := held
    refine ⟨Nat.find h, (Nat.find_spec h).1, rfl, at_, fun j lt => ?_⟩
    have := Nat.find_min h lt
    simp only [not_and, Option.isSome_iff_ne_none, ne_eq, not_not] at this
    exact this (by have := (Nat.find_spec h).1; omega)
  · simp at held

/-- The run's own key `t` is defined by the first state at or before `n`
holding a key of that name. -/
theorem LabeledRun.writeHolder_spec (r : LabeledRun w k cfg) {n : Nat} {t : Tls.TrafficKey}
    {p : State × Traffic} (held : r.writeHolder n t = some p) :
    ∃ m, m ≤ n ∧ p.1 = r.states m ∧ r.writeAt m t = some p.2 ∧
      ∀ j, j < m → r.writeAt j t = none := by
  unfold LabeledRun.writeHolder LabeledRun.writeStep at held
  split at held
  · rename_i h
    simp only [Option.bind_some, Option.map_eq_some_iff] at held
    obtain ⟨tr, at_, rfl⟩ := held
    refine ⟨Nat.find h, (Nat.find_spec h).1, rfl, at_, fun j lt => ?_⟩
    have := Nat.find_min h lt
    simp only [not_and, Option.isSome_iff_ne_none, ne_eq, not_not] at this
    exact this (by have := (Nat.find_spec h).1; omega)
  · simp at held

/-- A key some state at or before `n` holds has a holder. -/
theorem LabeledRun.readHolder_isSome (r : LabeledRun w k cfg) {n m : Nat} {t : Tls.TrafficKey}
    (le : m ≤ n) (at_ : (r.readAt m t).isSome) : (r.readHolder n t).isSome := by
  have h : ∃ m, m ≤ n ∧ (r.readAt m t).isSome := ⟨m, le, at_⟩
  unfold LabeledRun.readHolder LabeledRun.readStep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have := (Nat.find_spec h).2
  simp only [Option.bind_some, Option.isSome_map]
  exact this

theorem LabeledRun.writeHolder_isSome (r : LabeledRun w k cfg) {n m : Nat} {t : Tls.TrafficKey}
    (le : m ≤ n) (at_ : (r.writeAt m t).isSome) : (r.writeHolder n t).isSome := by
  have h : ∃ m, m ≤ n ∧ (r.writeAt m t).isSome := ⟨m, le, at_⟩
  unfold LabeledRun.writeHolder LabeledRun.writeStep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have := (Nat.find_spec h).2
  simp only [Option.bind_some, Option.isSome_map]
  exact this

/-- At its holder, the run's read crypto is the engine's open: the same
suite, key and nonce construction (`ReceiveRecord.encrypted`). -/
theorem LabeledRun.readCrypto_holder (r : LabeledRun w k cfg) {n : Nat} {t : Tls.TrafficKey}
    {c : State} {tr : Traffic} (held : r.readHolder n t = some (c, tr)) :
    (∀ nonce additional ciphertext, (r.readCrypto n).decrypt t nonce additional ciphertext =
      (k.suite (trafficSuite c tr)).bind fun info =>
        k.aeadOpen (trafficSuite c tr) (keyBytes w k c tr info) nonce additional ciphertext) ∧
    (∀ info, k.suite (trafficSuite c tr) = some info → (r.readCrypto n).iv t = trafficIv w k c tr info) := by
  refine ⟨fun _ _ _ => by simp [LabeledRun.readCrypto, held], fun info suite => ?_⟩
  simp [LabeledRun.readCrypto, held, LabeledRun.readInfo, infoOf, suite]

/-- At its holder, the run's seal and IV are the engine's (`recordSeal`,
`recordIv` of TlsRecordRefinement). -/
theorem LabeledRun.recordSeal_holder (r : LabeledRun w k cfg) {n : Nat} {t : Tls.TrafficKey}
    {c : State} {tr : Traffic} (held : r.writeHolder n t = some (c, tr)) (info : SuiteInfo)
    (suite : k.suite (trafficSuite c tr) = some info) :
    r.recordSeal n t = k.aeadSeal (trafficSuite c tr) (keyBytes w k c tr info) ∧
      r.recordIv n t = trafficIv w k c tr info := by
  have i : r.writeInfo n t = info := by
    simp [LabeledRun.writeInfo, held, infoOf, suite]
  constructor
  · simp [LabeledRun.recordSeal, held, i]
  · simp [LabeledRun.recordIv, held, i]

/-- The holder is the first state holding the name. -/
theorem LabeledRun.readHolder_eq (r : LabeledRun w k cfg) {n m : Nat} {t : Tls.TrafficKey}
    {tr : Traffic} (le : m ≤ n) (at_ : r.readAt m t = some tr)
    (before : ∀ j, j < m → r.readAt j t = none) : r.readHolder n t = some (r.states m, tr) := by
  have h : ∃ m, m ≤ n ∧ (r.readAt m t).isSome := ⟨m, le, by simp [at_]⟩
  have first : Nat.find h = m := by
    rw [Nat.find_eq_iff]
    refine ⟨⟨le, by simp [at_]⟩, fun j lt => ?_⟩
    simp [before j lt]
  unfold LabeledRun.readHolder LabeledRun.readStep
  rw [dite_eq_left_of_eq_true (eq_true h), first]
  simp [at_]

end Run

/-! ## A witness: the accepted client run

`HandshakeExample.acceptedRun` installs the server's handshake key at step
3 and reads EncryptedExtensions, Certificate, CertificateVerify and
Finished under it (steps 3 to 6). Under every labeling, the run's
handshake read key is the one the state before step 3 holds, and at each of
those steps the engine's own read key has the same secret, suite and hash,
so the run's decryption is the engine's open at every one of them. -/

section Witness

open HandshakeExample

theorem accepted_readAt_handshake (r : LabeledRun codec crypto config)
    (h : r.toRun = acceptedRun) (m : Nat) :
    r.readAt m .handshake = if 3 ≤ m ∧ m ≤ 6 then some (r.states m).read else none := by
  have states : r.states = HandshakeExample.states := congrArg Run.states h
  unfold LabeledRun.readAt heldTraffic
  rw [states]
  match m with
  | 0 | 1 | 2 | 7 => simp [readKeys, trafficName, HandshakeExample.states, start, shared, afterHello,
      afterServerHello, afterExtensions, afterCertificate, afterVerify, afterFinished]
  | 3 | 4 | 5 | 6 => simp [readKeys, trafficName, HandshakeExample.states, start, shared, afterHello,
      afterServerHello, afterExtensions, afterCertificate, afterVerify]
  | m + 8 => simp [readKeys, trafficName, HandshakeExample.states, start, shared, afterHello,
      afterServerHello, afterExtensions, afterCertificate, afterVerify, afterFinished, connected]

/-- On the accepted run the handshake read key is defined at step 3, and at
every step that reads under it (3 to 6) the run's decryption is the
engine's open with that step's own read key. -/
theorem accepted_readCrypto (r : LabeledRun codec crypto config) (h : r.toRun = acceptedRun)
    {n m : Nat} (le : 6 ≤ n) (lo : 3 ≤ m) (hi : m ≤ 6) :
    r.readHolder n .handshake = some (afterServerHello, afterServerHello.read) ∧
    ∀ nonce additional ciphertext,
      (r.readCrypto n).decrypt .handshake nonce additional ciphertext =
        (crypto.suite (r.states m).suite).bind fun info =>
          crypto.aeadOpen (r.states m).suite (keyBytes codec crypto (r.states m) (r.states m).read info)
            nonce additional ciphertext := by
  have states : r.states = HandshakeExample.states := congrArg Run.states h
  have at3 := accepted_readAt_handshake r h 3
  simp only [show (3 ≤ 3 ∧ 3 ≤ 6) from ⟨le_refl _, by omega⟩] at at3
  have before : ∀ j, j < 3 → r.readAt j .handshake = none := by
    intro j lt
    rw [accepted_readAt_handshake r h j]
    simp; omega
  have held := r.readHolder_eq (n := n) (by omega) at3 before
  rw [states] at held
  refine ⟨held, fun nonce additional ciphertext => ?_⟩
  rw [(r.readCrypto_holder held).1, states]
  have same : HandshakeExample.states m = afterServerHello ∨ HandshakeExample.states m = afterExtensions ∨
      HandshakeExample.states m = afterCertificate ∨ HandshakeExample.states m = afterVerify := by
    match m, lo, hi with
    | 3, _, _ => exact Or.inl rfl
    | 4, _, _ => exact Or.inr (Or.inl rfl)
    | 5, _, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 6, _, _ => exact Or.inr (Or.inr (Or.inr rfl))
  rcases same with e | e | e | e <;> rw [e] <;> rfl

end Witness

#print axioms LabeledRun.readHolder_eq
#print axioms accepted_readCrypto
#print axioms LabeledRun.readCrypto
#print axioms LabeledRun.readHolder_spec
#print axioms LabeledRun.writeHolder_spec
#print axioms LabeledRun.readHolder_isSome
#print axioms LabeledRun.writeHolder_isSome
#print axioms LabeledRun.readCrypto_holder
#print axioms LabeledRun.recordSeal_holder

end

end TlsEngine
