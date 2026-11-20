import MptcpEngineSpec

/-!
# The engine keeps the protocol's connection rules

`MptcpEngineSpec.ProtocolRules` states RFC 8684's connection rules as
relations. `MptcpEngineSpec` is the engine: functions on a connection's
state. The theorems here say that those functions keep the rules, one rule
at a time.

| RFC section | Rule | Engine definition | Theorem |
| --- | --- | --- | --- |
| 8684 3.3.1 | `MappingSenderOk`: the checksum a sender writes is the TCP checksum | `sendingDeclaration`, `dataFinTimeout` | `sendingDeclaration_checksum`, `checksum_eq` |
| 8684 3.3.1 | `MappingAcceptedOk`: a mapping is accepted only with a valid checksum | `commitMapping` (`checksumValid`) | `checksumValid_iff` |
| 8684 3.3.1 | `PromoteDsn`: a 32-bit DSN in the window resolves to itself, old data never into the window | `resolve`, `liftSequence`, `ValidConfig` | `promote_window`, `resolve_short_window` |
| 8684 3.3.5 | `SendBufferSizeOk` | `ValidConfig` | `sendBuffer_rule` |
| 8684 3.4.1 | `AddAddrReceive`: only an ADD_ADDR with the sender's HMAC is accepted and echoed | `receiveAddress` | `addressAction_rule`, `receiveAddress_forged`, `receiveAddress_echo` |
| 8684 3.2, 9293 3.8.3 | `PreEstablishedTimeoutOk`: the third JOIN packet is resent until R2 | `joinTimeout`, `ValidConfig` | `joinTimeout_gives_up`, `joinTimeout_rule` |
| 8684 3.7 | `ChecksumFailureReply`: MP_FAIL on the ACK only with one subflow and contiguous data | `checksumFailure`, `fallbackView` | `failureReply_rule` |
| 8684 3.1 | `InitiatorFirstDataOk`: the first data repeats MP_CAPABLE, without DATA_FIN | `DispatchAllowed` | `first_data_form` |
| 8684 3, 3.4.1 | `DupAckCongestionOk`: only DSS-only duplicate ACKs count as congestion | `congestionOptionsEligible` | `congestion_rule` |
| 8684 3.3.8 | `BackupUseOk`: a backup subflow carries data only when no other can | `DispatchAllowed` | `backup_rule` |
| 8684 3.2 | `PreEstablishedSendOk`: no data before the subflow is established | `DispatchAllowed` | `dispatch_established` |
-/

namespace MptcpEngine.RulesHold

open MptcpSpec MptcpEngine

/-! ## DSS checksum (RFC 8684 section 3.3.1) -/

/-- The engine's checksum is the protocol's `dssChecksum`. -/
theorem checksum_eq (dsn : UInt64) (ssn : UInt32) (length : UInt16) (bytes : Bytes) :
    checksum dsn ssn length bytes = dssChecksum dsn ssn length bytes := rfl

/-- The engine accepts a checksum exactly when the protocol's receiver test
`dssChecksumValid` holds. -/
theorem checksumValid_iff (dsn : UInt64) (ssn : UInt32) (length : UInt16) (bytes : Bytes)
    (value : UInt16) :
    checksumValid dsn ssn length bytes value = true ↔
      dssChecksumValid dsn ssn length bytes value := by
  simp only [checksumValid, decide_eq_true_eq]

/-- `MappingSenderOk`, checksum clause: the checksum of a mapping the engine
declares is the TCP checksum over the pseudo-header and the covered data. -/
theorem sendingDeclaration_checksum (s : State) (d : Dispatch) (cs : UInt16)
    (written : (sendingDeclaration s d).checksum = some cs) :
    cs = dssChecksum (wire s.localKey d.dsn) (UInt32.ofNat d.ssn) (UInt16.ofNat d.mappingLength)
      ((s.sendQueue.drop (d.dsn - s.sendBase)).take
        (d.mappingLength - if d.dataFin then 1 else 0)) := by
  unfold sendingDeclaration at written
  dsimp only at written
  split at written
  · exact (Option.some.inj written).symm
  · cases written

/-! ## Promoting a 32-bit DSN (RFC 8684 section 3.3.1) -/

/-- `PromoteDsn`: with a receive window of at most 2^31, the value a 32-bit
DSN lifts to has the received low bits, is the DSN itself when that is in the
window, and is never in the window when the DSN is old data. `origin` is the
IDSN and `reference` the offset of the next octet expected. -/
theorem promote_window (origin reference rwnd : Nat) (d : UInt64) (k : Nat)
    (window : rwnd ≤ 2 ^ 31)
    (lifted : liftSequence origin reference (d.toNat % 2 ^ 32) 32 = some k) :
    PromoteDsn (UInt64.ofNat (origin + reference)) rwnd d (UInt64.ofNat (origin + k)) := by
  have raw : d.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have wide : d.toNat < 18446744073709551616 := d.toNat_lt
  simp only [liftSequence, offsetFrom, Nat.reducePow, Nat.reduceDiv] at lifted
  simp only [Nat.reducePow] at window
  have facts : (origin + k) % 4294967296 = d.toNat % 4294967296 ∧
      origin + k ≤ origin + reference + 2147483648 ∧
      origin + reference ≤ origin + k + 2147483648 := by
    split at lifted
    · split at lifted
      · cases lifted
      · have found := Option.some.inj lifted
        omega
    · split at lifted
      · split at lifted
        · cases lifted
        · have found := Option.some.inj lifted
          omega
      · split at lifted
        · cases lifted
        · have found := Option.some.inj lifted
          omega
  obtain ⟨low, upper, lower⟩ := facts
  simp only [PromoteDsn, UInt64.toNat_ofNat', Nat.reducePow]
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro inWindow
    apply UInt64.toNat.inj
    rw [UInt64.toNat_ofNat']
    simp only [Nat.reducePow]
    omega
  · intro beyond within inWindow
    omega

/-- `PromoteDsn` for the engine's own resolution of a mapping's 32-bit DSN:
the reference is the next octet expected, `rcvNxt`, and the window is at most
the receive buffer, which `ValidConfig` holds below 2^31. -/
theorem resolve_short_window (c : Config) (valid : ValidConfig c) (key : UInt64)
    (rcvNxt rwnd : Nat) (d : UInt64) (k : Nat) (window : rwnd ≤ c.receiveBuffer)
    (resolved : resolve key rcvNxt (.short (UInt32.ofNat (d.toNat % 2 ^ 32))) = some k) :
    PromoteDsn (wire key rcvNxt) rwnd d (wire key k) := by
  have bound : rwnd ≤ 2 ^ 31 := by
    have limit := valid.2.1
    simp only [receiveWindowMax, Nat.reducePow] at limit ⊢
    omega
  have low : (UInt32.ofNat (d.toNat % 2 ^ 32)).toNat = d.toNat % 2 ^ 32 := by
    rw [UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  have same : ∀ n, wire key n = UInt64.ofNat ((idsn key).toNat + n) := by
    intro n
    apply UInt64.toNat.inj
    rw [wire, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
  rw [same, same]
  apply promote_window _ _ _ _ _ bound
  rw [← low]
  exact resolved

/-! ## Buffers (RFC 8684 section 3.3.5) -/

/-- `SendBufferSizeOk`: "The send buffer MUST, at a minimum, be as big as the
receive buffer". -/
theorem sendBuffer_rule (c : Config) (valid : ValidConfig c) :
    SendBufferSizeOk c.sendBuffer c.receiveBuffer := valid.1

/-! ## ADD_ADDR (RFC 8684 section 3.4.1) -/

/-- What `receiveAddress` does with a received ADD_ADDR, as the protocol's
action: an echo and an option whose HMAC is not the peer's are ignored; any
other is accepted and echoed. -/
def addressAction (s : State) (a : AddAddr) : AddAddrAction :=
  if a.echo || a.truncHmac != some (addressMac s.peerKey s.localKey a) then .ignore
  else .acceptAndEcho (addAddrEcho a)

/-- `AddAddrReceive`: the engine accepts and echoes only an ADD_ADDR that
carries the HMAC its sender computes. -/
theorem addressAction_rule (s : State) (a : AddAddr) :
    AddAddrReceive s.peerKey s.localKey a (addressAction s a) := by
  unfold addressAction
  by_cases echo : a.echo = true
  · simp only [echo, Bool.true_or, ↓reduceIte]
    exact True.intro
  · by_cases mac : a.truncHmac = some (addressMac s.peerKey s.localKey a)
    · have fresh : a.echo = false := by simpa using echo
      simp only [fresh, mac, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fresh, mac, rfl⟩
    · have forged : (a.truncHmac != some (addressMac s.peerKey s.localKey a)) = true := by
        simpa using mac
      simp only [forged, Bool.or_true, ↓reduceIte]
      exact True.intro

/-- A fresh ADD_ADDR whose HMAC is not the peer's changes nothing: no echo,
no stored address, no subflow to open. -/
theorem receiveAddress_forged (s : State) (r : Segment) (a : AddAddr) (keep : Bool)
    (fresh : a.echo = false)
    (forged : a.truncHmac ≠ some (addressMac s.peerKey s.localKey a)) :
    receiveAddress s r a keep = s := by
  have differs : (a.truncHmac != some (addressMac s.peerKey s.localKey a)) = true := by
    simpa using forged
  unfold receiveAddress
  simp only [fresh, Bool.false_eq_true, ↓reduceIte, differs]

/-- The echo `receiveAddress` builds for an accepted ADD_ADDR is the
protocol's: the same option with E = 1 and no HMAC. -/
theorem receiveAddress_echo (a : AddAddr) :
    ({ a with echo := true, truncHmac := none } : AddAddr) = addAddrEcho a := rfl

/-! ## The third JOIN packet (RFC 8684 section 3.2, RFC 9293 section 3.8.3) -/

/-- The path is given up only once the handshake packet has gone unanswered
for R2. -/
theorem joinTimeout_gives_up (s : State) (p : Path) (due : expired s.now p.due = true)
    (old : p.handshakeSentAt + s.config.joinTimeoutMs ≤ s.now) :
    joinTimeout s p = reset s p .mptcpSpecific := by
  unfold joinTimeout
  simp [due, old]

/-- `PreEstablishedTimeoutOk`: under a valid configuration, the reset
`joinTimeout` sends comes at or after R2, and R2 is at least 100 seconds. -/
theorem joinTimeout_rule (s : State) (valid : ValidConfig s.config) (p : Path) (k : JoinKeys)
    (nonceA nonceB : UInt32) (opts : List MptcpSpec.MptcpOption)
    (old : p.handshakeSentAt + s.config.joinTimeoutMs ≤ s.now) :
    PreEstablishedTimeoutOk k nonceA nonceB (.rst opts) [] s.config.joinTimeoutMs
      (s.now - p.handshakeSentAt) := by
  have limit := valid.2.2.1
  simp only [PreEstablishedTimeoutOk, r2MinMs, joinTimeoutMinMs] at limit ⊢
  omega

/-! ## Checksum failure (RFC 8684 section 3.7) -/

/-- The reply `checksumFailure` gives on mapping `d`, as the protocol sees
it. `checksumFailure` branches on the same test, `FallbackView.canKeep` of
`fallbackView`: MP_FAIL on the subflow-level ACK when `FallbackView.canKeep`
holds, otherwise a RST with the "Middlebox interference" reason and MP_FAIL. -/
def failureReply (s : State) (d : Declared) : Reply :=
  if (fallbackView s d.path).canKeep d.path then
    .segment ⟨false, true, false⟩ [.fail (wire s.peerKey d.dsn)]
  else
    .rst [.tcpRst s.config.resetTransient .middleboxInterference, .fail (wire s.peerKey d.dsn)]

/-- `ChecksumFailureReply`: the reply meets the protocol's rule for the
engine's own view of the subflows and the data in flight. -/
theorem failureReply_rule (s : State) (d : Declared) :
    ChecksumFailureReply ((fallbackView s d.path).canKeep d.path) (wire s.peerKey d.dsn)
      (failureReply s d) := by
  unfold failureReply
  split
  · rename_i keep
    exact ⟨keep, rfl, rfl, List.mem_singleton.mpr rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

/-! ## The first data (RFC 8684 section 3.1) -/

/-- `InitiatorFirstDataOk`: the initiator's first data, sent before any Data
ACK has arrived, starts at subflow position 1 and carries no DATA_FIN: the
MP_CAPABLE that carries its mapping has no such flag. -/
theorem first_data_form (s : State) (d : Dispatch) (p : Path) (allowed : DispatchAllowed s d)
    (path : getPath s d.path = some p) (first : s.initialPath = some p.id)
    (initiator : s.initiator = true) (unconfirmed : s.dataAckSeen = false)
    (start : d.dsn = 1) (data : 0 < d.count) :
    d.ssn = 1 ∧ d.dataFin = false := by
  obtain ⟨q, found, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, form, _⟩ := allowed
  have same : q = p := Option.some.inj (found.symm.trans path)
  subst same
  exact form first initiator unconfirmed start data

/-! ## Scheduling rules (RFC 8684 sections 3, 3.2, 3.3.8, 3.4.1) -/

/-- `DupAckCongestionOk`: an ACK the engine passes to TCP's duplicate-ACK
accounting carries no MPTCP option but DSS. -/
theorem congestion_rule (options : List MptcpOption)
    (eligible : congestionOptionsEligible options = true) :
    ∀ o ∈ options, ∃ d, o = .dss d := by
  intro o member
  have one := List.all_eq_true.mp eligible o member
  cases o <;> simp_all

/-- `BackupUseOk`: data goes on a subflow the peer marked as backup only when
every established, functioning subflow is one. -/
theorem backup_rule (s : State) (d : Dispatch) (p : Path) (allowed : DispatchAllowed s d)
    (path : getPath s d.path = some p) (backup : p.backup = true) :
    ∀ other ∈ s.paths, other.phase = .established → other.functioning = true →
      other.backup = true := by
  obtain ⟨q, found, _, _, _, _, _, _, _, rule, _⟩ := allowed
  have same : q = p := Option.some.inj (found.symm.trans path)
  subst same
  exact rule backup

/-- `PreEstablishedSendOk`: the engine sends data only on an established
subflow, so never in PRE_ESTABLISHED. -/
theorem dispatch_established (s : State) (d : Dispatch) (p : Path) (allowed : DispatchAllowed s d)
    (path : getPath s d.path = some p) : p.phase = .established := by
  obtain ⟨q, found, phase, _⟩ := allowed
  have same : q = p := Option.some.inj (found.symm.trans path)
  subst same
  exact phase

end MptcpEngine.RulesHold
