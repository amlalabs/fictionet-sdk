import DhcpEngineSpec.ClientLifecycle

/-! # Address withdrawal reaches the address's users

Architecture review must-fix 4: DHCP can withdraw an address that the
layers using it keep. The shared contract is `AddressView` in core
address-spec: DHCP's view is `ClientState.addresses`, each call reports
`addressChanges`, and each consumer applies them before any later send.

General results, for every client run:
- `pump_unexpired`, `transition_view_live`, `run_view_live`: after any
  call, every address in the view belongs to an unexpired lease. Undrained
  output never keeps an expired address in the view.
- `tick_expiry`: a tick that reaches the lease's expiry ends in exactly
  the expiry state, in that call.

The review's witness, with what each owner does
(`expiry_owner_duties`, `reacquire_selects_b`):
- the DHCP client bound to A, in REBINDING, with its rebinding DHCPREQUEST
  from A still queued, and an application datagram from A queued in the
  host;
- the lease expires; nobody drains DHCP's queue, so the `stopAddress`
  notice waits behind the old outputs (the delayed observer);
- DHCP: A leaves the view in the expiry call and the call reports exactly
  `withdraw A`;
- IP: its own addresses follow the report, and RFC 1122's own-source rule
  refuses both queued sends from A at the transmission boundary;
- DHCP then acquires B with the same observer still delayed; the view and
  IP's addresses hold B, so a later lookup selects B, and A stays refused.

Release (`release_run`, `release_drain_withdraws`,
`release_never_past_expiry`): the address stays in the view while the
DHCPRELEASE waits, so the RELEASE leaves from it; the drain that hands it
on withdraws it, and expiry withdraws it even if the RELEASE never drains.
-/

namespace DhcpEngineSpec.AddressWithdrawal

open AddressesRoutes AddressesRoutes.AddressChange

/-! ## Every run -/

theorem pump_not_expire {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (pump : ClientPump c r s t) : timerKind c t ≠ some .expire := by
  induction pump with
  | done _ quiet => simp [quiet]
  | full _ _ notExpire _ _ _ => exact notExpire
  | step _ _ ih => exact ih

/-- RFC 2131 section 4.4.5: no pump ends with an expired lease. -/
theorem pump_unexpired {c : ClientConfig} {r : Entropy} {s t : ClientState}
    (pump : ClientPump c r s t) {l : Lease} (lease : t.lease = some l) :
    reached t.now l.expires = false := by
  have h := pump_not_expire pump
  cases due : reached t.now l.expires
  · rfl
  · exact absurd (by simp [timerKind, lease, due]) h

/-- Every address in the view after a call is the address of an unexpired
lease: the bound one, or a released one whose DHCPRELEASE is queued. -/
theorem transition_view_live {c : ClientConfig} {r : Entropy} {s t : ClientState}
    {a : ClientAction} {o : ClientObservation} (step : ClientTransition c r s a o t)
    {x : Dhcp.IPv4} (mem : x ∈ t.addresses) :
    ∃ l, (t.lease = some l ∨ (t.releasing = some l ∧ releaseQueued t x = true)) ∧
      l.configuration.address = x ∧ reached t.now l.expires = false := by
  cases step with
  | step _ pump =>
    simp only [ClientState.addresses, List.mem_map, List.mem_append, Option.mem_toList,
      Option.filter_eq_some_iff, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at mem
    obtain ⟨l, (lease | ⟨rel, queued, live⟩), rfl⟩ := mem
    · exact ⟨l, .inl lease, rfl, pump_unexpired pump lease⟩
    · exact ⟨l, .inr ⟨rel, queued⟩, rfl, live⟩

theorem run_view_live {c : ClientConfig} {r : Entropy} {actions observations}
    {t : ClientState} (run : ClientRun c r actions observations t)
    {x : Dhcp.IPv4} (mem : x ∈ t.addresses) :
    ∃ l, (t.lease = some l ∨ (t.releasing = some l ∧ releaseQueued t x = true)) ∧
      l.configuration.address = x ∧ reached t.now l.expires = false := by
  cases run with
  | nil => simp [ClientState.addresses] at mem
  | append _ step => exact transition_view_live step mem

theorem expired_quiet (c : ClientConfig) (r : Entropy) (s : ClientState) (l : Lease) :
    timerKind c (expireClient r s l) = none := by
  simp [timerKind, expireClient, restartClient, reached]
  omega

/-- RFC 2131 section 4.4.5: a tick that reaches expiry ends that call in
the expiry state; the lease is gone from the view in that call. -/
theorem tick_expiry {c : ClientConfig} {r : Entropy} {s t : ClientState} {ms : Nat}
    {o : ClientObservation} {l : Lease} (step : ClientTransition c r s (.tick ms) o t)
    (lease : s.lease = some l) (due : reached (s.now + ms) l.expires = true) :
    t = expireClient r { s with now := s.now + ms } l ∧ t.lease = none := by
  cases step with
  | step operation rest =>
    cases operation with
    | tick advance =>
      cases advance with
      | current pump =>
        have same := ClientOutputBound.due_expiry (s := { s with now := s.now + ms }) (l := l) lease due pump
        subst same
        have quiet := ClientCapacity.quiet_pump rest (expired_quiet _ _ _ _)
        subst quiet
        exact ⟨rfl, rfl⟩

#print axioms pump_unexpired
#print axioms transition_view_live
#print axioms run_view_live
#print axioms tick_expiry

/-! ## The review's witness: expiry with a queued send and a delayed observer -/

open Satisfiable ClientLifecycle

/-- The leased address, 192.0.2.10, and the next one, 192.0.2.11. -/
def addrA : Dhcp.IPv4 := 0xc000020a
def addrB : Dhcp.IPv4 := 0xc000020b

/-- The view as IP's IPv4 addresses. -/
def view4 (s : ClientState) : List (BitVec 32) := s.addresses.map UInt32.toBitVec

/-- The host interface, configured from DHCP's view in REBINDING. -/
def host : Host4 := { own := view4 rebinding, directedBroadcast := [0xc00002ff], groups := [] }

/-- An application datagram from A to 192.0.2.1, queued in the host. -/
def appSource : BitVec 32 := addrA.toBitVec
def appDestination : BitVec 32 := 0xc0000201

/-- The DHCP client's own queued sends whose source is A. -/
def queuedFrom (s : ClientState) (a : Dhcp.IPv4) : Bool :=
  s.outputs.any fun o => match o with
    | .send x => x.dest.srcIp == some a
    | _ => false

private theorem rebind_due' :
    timerKind exampleClient { cRenewing with now := cRenewing.now + 1350000 } =
      some .rebind := by decide

private theorem rebinding_quiet : timerKind exampleClient rebinding = none := by decide

/-- The expiry call. -/
theorem expiry_step : ClientTransition exampleClient exampleEntropy rebinding
    (.tick 450000) .consumed expired :=
  .step (.tick (.current (.step (.expire _ candidateLease (by decide) (by decide))
    (.done _ (expired_quiet _ _ _ _))))) (.done _ (expired_quiet _ _ _ _))

/-- The run that reaches it, from an empty client. -/
theorem expiry_run :
    ClientRun exampleClient exampleEntropy
      [.command (.boot (some savedLease)), .drain, .receive ackMessage,
        .probe 0xc000020a .clear, .tick 1800000, .tick 1350000, .tick 450000]
      [.consumed, .output (some (.send rebootRequest)), .consumed, .consumed,
        .consumed, .consumed, .consumed] expired :=
  client_lifecycle.1

/-- IP's addresses after the expiry call's changes. -/
def hostAfterExpiry : Host4 :=
  host.configure (diff (view4 rebinding) (view4 expired))

/-- What each owner does when the lease on A expires with sends from A
queued and the notice reader delayed. -/
theorem expiry_owner_duties :
    -- Before: A is in DHCP's view and IP's addresses; both queued sends
    -- from A would pass the own-source rule.
    rebinding.addresses = [addrA] ∧ queuedFrom rebinding addrA = true ∧
    MaySend4 host false true false appSource appDestination ∧
    -- DHCP: A leaves the view in the expiry call, which reports exactly
    -- its withdrawal. Its own rebinding request from A is still queued,
    -- and the `stopAddress` notice waits for the delayed reader.
    expired.addresses = [] ∧ addressChanges rebinding expired = [.withdraw addrA] ∧
    queuedFrom expired addrA = true ∧
    expired.outputs.getLast? = some (.notice (.stopAddress addrA)) ∧
    -- IP: its addresses are DHCP's new view, and the own-source rule
    -- refuses every send from A, the queued datagram and DHCP's request.
    Current hostAfterExpiry.own (view4 expired) ∧
    (∀ (initializing outside linkBroadcast : Bool) (destination : BitVec 32),
      ¬ MaySend4 hostAfterExpiry initializing outside linkBroadcast appSource destination) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    configure_current (fun _ => Iff.rfl), ?_⟩
  intro initializing outside linkBroadcast destination
  exact withdrawn_source_refused4 (by decide) (by decide) _ _ _ _

#print axioms expiry_owner_duties

/-! ## Reacquiring B with the observer still delayed -/

/-- INIT after expiry: the start timer sends a DHCPDISCOVER. -/
def e1 : ClientState := startClient exampleClient exampleEntropy { expired with now := expired.now + 1000 }

/-- A server's DHCPOFFER of B. -/
def offerB : Message where
  msgType := .offer
  htype := 1
  hwAddr := [2, 0, 0, 0, 0, 1]
  xid := 0x12345678
  yiaddr := addrB
  serverId := some 0xc0000201
  leaseTime := some (.seconds 3600)

/-- The offer is collected and, with a zero collection window, chosen. -/
def e2 : ClientState := chooseOffer exampleClient exampleEntropy (collectOffer exampleClient e1 offerB) offerB

/-- The DHCPACK for B. -/
def ackB : Message := { offerB with msgType := .ack }

def leaseB : Lease where
  configuration := ⟨addrB, [], 0, [], []⟩
  server := 0xc0000201
  origin := 3601000
  t1 := some 5401000
  t2 := some 6751000
  expires := some 7201000

/-- The ACK is taken: B is being checked. -/
def e3 : ClientState := acceptAck exampleClient exampleEntropy e2 ackB leaseB

def candidateB : Lease := (e3.candidate.map (·.lease)).getD leaseB

/-- The check came back clear: BOUND to B. -/
def e4 : ClientState := bindClient exampleClient e3 candidateB

private theorem e1_quiet : timerKind exampleClient e1 = none := by decide
private theorem e2_quiet : timerKind exampleClient e2 = none := by decide
private theorem e3_quiet : timerKind exampleClient e3 = none := by decide
private theorem e4_quiet : timerKind exampleClient e4 = none := by decide

private theorem collected_choose :
    timerKind exampleClient (collectOffer exampleClient e1 offerB) = some .choose := by decide

theorem reacquire_run :
    ClientRun exampleClient exampleEntropy
      [.command (.boot (some savedLease)), .drain, .receive ackMessage,
        .probe 0xc000020a .clear, .tick 1800000, .tick 1350000, .tick 450000,
        .tick 1000, .receive offerB, .receive ackB, .probe addrB .clear]
      [.consumed, .output (some (.send rebootRequest)), .consumed, .consumed,
        .consumed, .consumed, .consumed, .consumed, .consumed, .consumed, .consumed] e4 := by
  have start : ClientTransition exampleClient exampleEntropy expired (.tick 1000) .consumed e1 :=
    .step (.tick (.current (.step (.start _ (by decide) (by decide)) (.done _ e1_quiet))))
      (.done _ e1_quiet)
  have offer : ClientTransition exampleClient exampleEntropy e1 (.receive offerB) .consumed e2 :=
    .step (.receive (.done _ e1_quiet) (by decide) (.offer _ _ (by decide) (by decide)))
      (.step (.choose _ offerB collected_choose (by decide) (by decide) (by decide) (by decide))
        (.done _ e2_quiet))
  have ack : ClientTransition exampleClient exampleEntropy e2 (.receive ackB) .consumed e3 :=
    .step (.receive (.done _ e2_quiet) (by decide)
      (.ack _ _ _ (by decide) (by decide) (by decide) rfl (by decide))) (.done _ e3_quiet)
  have probe : ClientTransition exampleClient exampleEntropy e3 (.probe addrB .clear) .consumed e4 :=
    .step (.clear (.done _ e3_quiet) (by decide) (by decide) (by decide)) (.done _ e4_quiet)
  exact .append (.append (.append (.append expiry_run start) offer) ack) probe

/-- IP's addresses after the four reacquisition calls' changes. -/
def hostWithB : Host4 :=
  hostAfterExpiry.configure (diff (view4 e3) (view4 e4))

/-- RFC 2131 section 4.4.5: the client acquires B while the delayed reader
still has not drained the old `stopAddress` notice. The view and IP's
addresses hold B and not A; a send from B passes the own-source rule and
a send from A is still refused. -/
theorem reacquire_selects_b :
    e1.addresses = [] ∧ e2.addresses = [] ∧ e3.addresses = [] ∧
    e4.addresses = [addrB] ∧ addressChanges e3 e4 = [.assign addrB] ∧
    .notice (.stopAddress addrA) ∈ e4.outputs ∧
    .notice (.addressChanged addrA addrB) ∈ e4.outputs ∧
    Current hostWithB.own (view4 e4) ∧
    MaySend4 hostWithB false true false addrB.toBitVec appDestination ∧
    (∀ (initializing outside linkBroadcast : Bool) (destination : BitVec 32),
      ¬ MaySend4 hostWithB initializing outside linkBroadcast appSource destination) := by
  have current : Current hostAfterExpiry.own (view4 e3) := by
    have h := (expiry_owner_duties).2.2.2.2.2.2.2.1
    have same : view4 e3 = view4 expired := by decide
    rw [same]
    exact h
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    configure_current current, by decide, ?_⟩
  intro initializing outside linkBroadcast destination
  exact withdrawn_source_refused4 (by decide) (by decide) _ _ _ _

#print axioms reacquire_run
#print axioms reacquire_selects_b

/-! ## Release: the DHCPRELEASE leaves from the address it releases -/

/-- The client's DHCPRELEASE for A (RFC 2131 Table 5), unicast from A. -/
def releaseSend : Send where
  message := {
    msgType := .release
    htype := 1
    hwAddr := [2, 0, 0, 0, 0, 1]
    xid := 0x12345678
    ciaddr := 0xc000020a
    serverId := some 0xc0000201
    diagnostic := some [82, 101, 108, 101, 97, 115, 101, 100] }
  dest := { srcIp := some 0xc000020a, dstIp := 0xc0000201, dstPort := 67 }

/-- `cReleased` with its first `k` outputs drained. -/
def drained (k : Nat) : ClientState := { cReleased with outputs := cReleased.outputs.drop k }

/-- The RELEASE is next in the queue. -/
abbrev releaseNext : ClientState := drained 3

/-- The drain that hands the RELEASE on has happened. -/
abbrev releaseSent : ClientState := drained 4

private theorem drained_quiet (k : Nat) : timerKind exampleClient (drained k) = none := by
  simp [timerKind, drained, cReleased, releaseClient, emitClient, reached]

private theorem drain_step (k : Nat) (o : ClientOutput)
    (h : (drained k).outputs = o :: (drained (k + 1)).outputs) :
    ClientTransition exampleClient exampleEntropy (drained k) .drain (.output (some o))
      (drained (k + 1)) := by
  have same : drained (k + 1) = { drained k with outputs := (drained (k + 1)).outputs } := rfl
  rw [same]
  exact .step (.drain _ o _ h) (.done _ (drained_quiet (k + 1)))

/-- An accepted run: bind A, release it, and drain the queue up to and
including the RELEASE. -/
theorem release_run : ∃ o0 o1 o2,
    ClientRun exampleClient exampleEntropy
      [.command (.boot (some savedLease)), .drain, .receive ackMessage,
        .probe 0xc000020a .clear, .command .release, .drain, .drain, .drain, .drain]
      [.consumed, .output (some (.send rebootRequest)), .consumed, .consumed, .consumed,
        .output (some o0), .output (some o1), .output (some o2),
        .output (some (.send releaseSend))] releaseSent := by
  obtain ⟨o0, h0⟩ : ∃ o, (drained 0).outputs = o :: (drained 1).outputs :=
    ⟨((drained 0).outputs.head?).getD (.notice .vendorUnavailable), by decide⟩
  obtain ⟨o1, h1⟩ : ∃ o, (drained 1).outputs = o :: (drained 2).outputs :=
    ⟨((drained 1).outputs.head?).getD (.notice .vendorUnavailable), by decide⟩
  obtain ⟨o2, h2⟩ : ∃ o, (drained 2).outputs = o :: (drained 3).outputs :=
    ⟨((drained 2).outputs.head?).getD (.notice .vendorUnavailable), by decide⟩
  have h3 : (drained 3).outputs = .send releaseSend :: (drained 4).outputs := by decide
  have released : ClientTransition exampleClient exampleEntropy cBound (.command .release)
      .consumed (drained 0) := by
    have same : drained 0 = cReleased := by simp [drained]
    rw [same]
    exact release_allowed
  refine ⟨o0, o1, o2, ?_⟩
  exact .append (.append (.append (.append (.append (.append (.append (.append (.append
    (.nil exampleClient_sound) boot_allowed) drain_allowed) ack_allowed) probe_allowed)
    released) (drain_step 0 o0 h0)) (drain_step 1 o1 h1)) (drain_step 2 o2 h2))
    (drain_step 3 _ h3)

/-- While the RELEASE waits, A stays in the view and IP admits the
RELEASE from A (RFC 1122 3.2.1.3). The drain that hands it on reports
exactly `withdraw A`; after it, IP refuses every send from A. -/
theorem release_drain_withdraws :
    cReleased.lease = none ∧ cReleased.addresses = [addrA] ∧ releaseNext.addresses = [addrA] ∧
    releaseSend.dest.srcIp = some addrA ∧
    MaySend4 host false true false addrA.toBitVec releaseSend.dest.dstIp.toBitVec ∧
    releaseSent.addresses = [] ∧ addressChanges releaseNext releaseSent = [.withdraw addrA] ∧
    (∀ (initializing outside linkBroadcast : Bool) (destination : BitVec 32),
      ¬ MaySend4 (host.configure (diff (view4 releaseNext) (view4 releaseSent)))
        initializing outside linkBroadcast addrA.toBitVec destination) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro initializing outside linkBroadcast destination
  exact withdrawn_source_refused4 (by decide) (by decide) _ _ _ _

/-- RFC 2131 section 4.4.5: an undrained RELEASE never keeps an expired
address. At the released lease's expiry the view is empty although the
RELEASE is still queued. -/
theorem release_never_past_expiry :
    candidateLease.expires = some 3600000 ∧
    releaseQueued { releaseNext with now := 3600000 } addrA = true ∧
    ({ releaseNext with now := 3600000 } : ClientState).addresses = [] := by
  decide

#print axioms release_run
#print axioms release_drain_withdraws
#print axioms release_never_past_expiry

end DhcpEngineSpec.AddressWithdrawal
