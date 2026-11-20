module
public import DhcpEngineSpec.ClientCapacity
@[expose] public section

/-! RFC 2131 section 3.2: a reboot NAK requires full discovery before
reusing saved configuration. It does not invalidate a fresh lease of the
same address. The old address blacklist and a complete corrected run
below distinguish those cases. These are specification checks. -/

namespace DhcpEngineSpec.RememberedLease

/-- The former rejection history, retained only for its counterexample. -/
structure Permanent where
  state : ClientState
  addresses : List Dhcp.IPv4

/-- The former NAK retained every rejected remembered address. -/
def permanentNak (r : Entropy) (s : Permanent) : Permanent :=
  let forbidden := if s.state.phase == .rebooting then
    s.state.remembered.toList.map (·.configuration.address) else []
  { state := nakClient r s.state, addresses := forbidden ++ s.addresses }

/-- The former successful bind did not retire the rejection history. -/
def permanentBind (c : ClientConfig) (s : Permanent) (l : Lease) : Permanent :=
  { state := bindClient c s.state l, addresses := s.addresses }

/-- The former boot refused every later lease of a rejected address. -/
def permanentBoot (r : Entropy) (s : Permanent) (saved : Option Lease) : Permanent :=
  let state := restartClient r { s.state with lastXid := none }
  { s with state := match saved with
    | some l => if s.addresses.contains l.configuration.address then state
        else { state with phase := .initReboot, remembered := some l, nextAt := some state.now }
    | none => state }

/-- A NAK followed by a fresh checked grant still prevented rebooting
that new grant under the old rule, for any configuration and entropy. -/
theorem permanent_rejects_new_lease (c : ClientConfig) (r : Entropy)
    (s : ClientState) (old fresh : Lease)
    (phase : s.phase = .rebooting) (saved : s.remembered = some old)
    (address : fresh.configuration.address = old.configuration.address) :
    let rejected := permanentNak r ⟨s, []⟩
    let granted := permanentBind c rejected fresh
    (permanentBoot r granted (some fresh)).state.phase = .init ∧
      (permanentBoot r granted (some fresh)).state.remembered = none := by
  simp [permanentNak, permanentBind, permanentBoot, phase, saved, address,
    restartClient]

/-- Every reboot NAK clears the saved lease and requires discovery,
irrespective of output history or previous rejections. -/
theorem nak_requires_discovery (r : Entropy) (s : ClientState)
    (phase : s.phase = .rebooting) :
    (nakClient r s).rebootRejected = true ∧
      (nakClient r s).remembered = none ∧ (nakClient r s).phase = .init := by
  simp [nakClient, restartClient, phase]

/-- Another saved lease supplied before a fresh grant cannot bypass the
required full discovery, even when it names a different address. -/
theorem rejected_boot_discovers (r : Entropy) (s : ClientState) (saved : Option Lease)
    (rejected : s.rebootRejected = true) :
    (bootClient r s saved).phase = .init ∧ (bootClient r s saved).remembered = none := by
  cases saved <;> simp [bootClient, restartClient, rejected]

/-- Exhausting retries cannot restore use of rejected saved configuration. -/
theorem rejected_no_fallback (c : ClientConfig) (r : Entropy) (s : ClientState)
    (phase : s.phase = .rebooting) (rejected : s.rebootRejected = true) :
    (giveUpClient c r s).phase = .init ∧ (giveUpClient c r s).lease = none := by
  cases saved : s.remembered <;>
    simp [giveUpClient, phase, rejected, restartClient, saved]

/-- A clear final check retires the rejection, including when the fresh
grant has the same address as the rejected saved lease. -/
theorem fresh_grant_reboots (c : ClientConfig) (r : Entropy) (s : ClientState) (l : Lease) :
    (bootClient r (bindClient c s l) (some l)).phase = .initReboot ∧
      (bootClient r (bindClient c s l) (some l)).remembered = some l := by
  simp [bootClient, bindClient, restartClient]

def config : ClientConfig := {
  htype := 1, hwAddr := [2, 0, 0, 0, 0, 1], clientId := none, prl := none,
  vendorClass := none, requestedIp := none, requestedLease := none,
  knownServer := none, maximumSize := 576, canReceiveUnconfiguredUnicast := false,
  defaults := [], recognizedVendors := [], acceptableServers := none,
  requiredOfferParameters := [], minimumOfferLease := .seconds 1,
  collectMilliseconds := 1, requestAttempts := 4, rebootFallback := true }

def entropy : Entropy := {
  word := fun _ => 0, bounded := fun _ n => ⟨0, Nat.zero_lt_succ n⟩ }

private theorem config_sound : config.Sound := by
  simp only [ClientConfig.Sound, config]
  exact ⟨by decide, by decide, by decide, by decide, by decide,
    ClientCapacity.recommended_sound, ClientCapacity.recommended_interval,
    by decide, by simp, by simp, by decide, by decide⟩

def old : Lease := {
  configuration := ⟨0xc000020a, [], 0, [], []⟩,
  server := 0xc0000201, origin := 0, t1 := none, t2 := none, expires := none }

def offer : Message := {
  msgType := .offer, htype := 1, hwAddr := config.hwAddr, xid := 0,
  yiaddr := old.configuration.address, serverId := some old.server,
  leaseTime := some .infinity }

def ack : Message := { offer with msgType := .ack }
def nak : Message := { offer with msgType := .nak, yiaddr := 0, leaseTime := none }
def initialBoot : ClientState := bootClient entropy {} (some old)
def rebooting : ClientState := startClient config entropy initialBoot
def rejected : ClientState := nakClient entropy rebooting
def selecting : ClientState := startClient config entropy { rejected with now := 1000 }
def collected : ClientState := collectOffer config selecting offer
def requesting : ClientState := chooseOffer config entropy { collected with now := 1001 } offer
-- The lease counts from the DHCPREQUEST sent at 1001 (RFC 2131 section 4.4.1).
def raw : Lease := { old with origin := 1001 }
def fresh : Lease := { raw with configuration := configured config ack }
def checking : ClientState := acceptAck config entropy requesting ack raw
def granted : ClientState := bindClient config checking fresh
def changed : ClientState := bootClient entropy
  { granted with lease := none, outputs := granted.outputs ++
    [.notice (.stopAddress fresh.configuration.address)] } (some fresh)
def verifiedAgain : ClientState := startClient config entropy changed

/-- A real run from the empty client: reboot NAK, DISCOVER, OFFER,
REQUEST, ACK, a clear address check, then a network change that verifies
the freshly granted lease of the same address. No outputs need be dropped. -/
theorem reissued_lease_run :
    ClientRun config entropy
      [.command (.boot (some old)), .receive nak, .tick 1000, .receive offer,
        .tick 1, .receive ack, .probe 0xc000020a .clear, .command .networkChanged]
      [.consumed, .consumed, .consumed, .consumed, .consumed, .consumed,
        .consumed, .consumed] verifiedAgain := by
  have bootStep : ClientTransition config entropy {} (.command (.boot (some old)))
      .consumed rebooting :=
    .step (.boot (.done _ rfl) rfl (by decide))
      (.step (.start initialBoot rfl (by decide)) (.done _ rfl))
  have nakStep : ClientTransition config entropy rebooting (.receive nak) .consumed rejected :=
    .step (.receive (.done _ rfl) (by decide)
      (.nak _ _ (by decide) (by decide) (by decide) rfl)) (.done _ rfl)
  have startStep : ClientTransition config entropy rejected (.tick 1000) .consumed selecting :=
    .step (.tick (.current (.step (.start _ rfl (by decide)) (.done _ rfl)))) (.done _ rfl)
  have offerStep : ClientTransition config entropy selecting (.receive offer) .consumed collected :=
    .step (.receive (.done _ rfl) (by decide) (.offer _ _ (by decide) rfl)) (.done _ rfl)
  have chooseStep : ClientTransition config entropy collected (.tick 1) .consumed requesting :=
    .step (.tick (.current (.step (.choose _ offer rfl (by decide) rfl
      (by decide) (by decide)) (.done _ rfl)))) (.done _ rfl)
  have ackStep : ClientTransition config entropy requesting (.receive ack) .consumed checking :=
    .step (.receive (.done _ rfl) (by decide)
      (.ack _ _ raw (by decide) (by decide) (by decide) rfl (by decide))) (.done _ rfl)
  have probeStep : ClientTransition config entropy checking (.probe 0xc000020a .clear)
      .consumed granted :=
    .step (.clear (.done _ rfl) rfl rfl (by decide)) (.done _ rfl)
  have changedStep : ClientTransition config entropy granted (.command .networkChanged)
      .consumed verifiedAgain :=
    .step (.changed (.done _ rfl) (by decide))
      (.step (.start changed rfl (by decide)) (.done _ rfl))
  exact .append (.append (.append (.append (.append (.append (.append
    (.append (.nil config_sound) bootStep) nakStep) startStep) offerStep)
      chooseStep) ackStep) probeStep) changedStep

theorem reissued_lease_remembered : verifiedAgain.phase = .rebooting ∧
    verifiedAgain.remembered = some fresh ∧
    fresh.configuration.address = old.configuration.address := by
  decide +kernel

/-- The old trace's last outcome (discovery instead of verification of
the new lease) is no longer a permitted network-change transition. -/
theorem old_outcome_rejected (t : ClientState) (oldPhase : t.phase = .init) :
    ¬ ClientTransition config entropy granted (.command .networkChanged) .consumed t := by
  intro transition
  cases transition with
  | step operation after =>
    cases operation with
    | changed before _ =>
      have same := ClientCapacity.quiet_pump before (by rfl)
      subst same
      change ClientPump config entropy changed t at after
      cases after with
      | done _ quiet => cases quiet
      | full _ full _ _ => exact full (by decide)
      | step timer rest =>
        have kind : timerKind config changed = some .start := rfl
        cases timer <;> simp_all only [Option.some.injEq, reduceCtorEq]
        have same := ClientCapacity.quiet_pump rest (by rfl)
        have phase := congrArg ClientState.phase same
        change t.phase = .rebooting at phase
        rw [oldPhase] at phase
        cases phase

#print axioms permanent_rejects_new_lease
#print axioms nak_requires_discovery
#print axioms rejected_boot_discovers
#print axioms rejected_no_fallback
#print axioms fresh_grant_reboots
#print axioms reissued_lease_run
#print axioms reissued_lease_remembered
#print axioms old_outcome_rejected

end DhcpEngineSpec.RememberedLease
