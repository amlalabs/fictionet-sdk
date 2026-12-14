import DhcpSpecTests.Timers

namespace Dhcp
namespace SpecTests

open Examples
open Run

/-! ## A DHCPDECLINE names the client's own address (`ServerStep`, `ServerDb.holds`) -/

/-- 192.0.2.10 offered to client `k` and marked not available at 0. -/
private def dbMarked (k : ClientKey) : ServerDb :=
  { offeredTo k with
    unavailable := fun a => a = 0xC000020A
    declinedAt := fun a => if a = 0xC000020A then some 0 else none }

/-- A client other than the one of `exDecline`. -/
private def stranger : ClientKey := .clientId [7]

/-- Positive witness: the client 192.0.2.10 is offered to declines it, and
the server marks it not available. -/
theorem decline_own_pos :
    ServerStep self cfg 0 iface (offeredTo (cfg.key exDecline iface)) exDecline none
      (dbMarked (cfg.key exDecline iface)) := by
  unfold ServerStep
  rw [show exDecline.op = .bootRequest from rfl,
      show exDecline.msgType = some .decline by decide +kernel]
  refine ⟨rfl, ?_⟩
  rw [show exDecline.serverId = some 0xC0000201 by decide +kernel]
  have hrip : exDecline.requestedIp = some 0xC000020A := by decide +kernel
  refine ⟨fun _ => ⟨fun _ => ?_, fun hn =>
    absurd ⟨0xC000020A, hrip, Or.inr (by simp [offeredTo])⟩ hn⟩, fun h => absurd rfl h⟩
  refine ⟨fun a => ?_, fun a => ?_, by simp [offeredTo, dbMarked], fun _ _ => rfl⟩
  · simp [dbMarked, offeredTo, hrip, eq_comm]
  · simp [dbMarked, offeredTo, hrip, eq_comm]

/-- Negative witness: a client 192.0.2.10 is not offered to, and that holds
no lease of it, declines it; marking it breaks the rule. -/
theorem decline_stranger_neg :
    ¬ ServerStep self cfg 0 iface (offeredTo stranger) exDecline none (dbMarked stranger) := by
  intro h
  have hk : stranger ≠ cfg.key exDecline iface := by simp [stranger, ServerConfig.key]
  have hsame := decline_of_another_keeps (show exDecline.op = .bootRequest from rfl)
    (by decide +kernel) (show exDecline.serverId = some 0xC0000201 by decide +kernel)
    (show self 0xC0000201 from rfl) (decline_of_another_premise cfg 0 iface stranger hk) h
  have hu := congrFun hsame.2.1 0xC000020A
  simp [dbMarked, offeredTo] at hu

/-! ## Lease extension needs authority (`AckCommits`) -/

/-- The server of `cfg`, with no authority to extend any lease. -/
private def cfgNA : ServerConfig := { cfg with authority := fun _ => False }

/-- An INIT-REBOOT DHCPREQUEST for 192.0.2.10 from the client of `request`. -/
private def rebootReq : Message :=
  { discoverMessage with opts := collect [(53, [3]), (50, [192, 0, 2, 10])] }

/-- An INIT-REBOOT DHCPREQUEST for 192.0.2.11 from the client of `request`. -/
private def rebootOther : Message :=
  { discoverMessage with opts := collect [(53, [3]), (50, [192, 0, 2, 11])] }

private theorem reboot_key : cfgNA.key rebootReq iface = cfg.key request iface := by
  decide +kernel

private theorem active_db1 :
    db1.active 0 (cfg.key request iface) = some binding := by
  simp [ServerDb.active, db1, binding, ltT]

/-- The client's binding, extended to 7200 seconds. -/
private def db1Extended : ServerDb :=
  { db1 with binding := fun k =>
      if k = cfg.key request iface then some { binding with expiry := some 7200 } else none }

/-- Positive witness: without authority, the DHCPACK to the INIT-REBOOT of a
client that holds 192.0.2.10 keeps its expiry. -/
theorem ack_without_authority_pos : AckCommits cfgNA db1 db1 0 iface rebootReq ack := by
  unfold AckCommits
  rw [reboot_key]
  have hnet : netOf rebootReq iface = iface := by decide +kernel
  refine ⟨by unfold ServerConfig.onSubnet; rw [hnet]; decide +kernel, Or.inl trivial,
    ⟨id, fun k' hk' b hb => ?_⟩,
    ⟨binding, by simp [db1], rfl, rfl, rfl, ⟨.seconds 3600, by decide +kernel,
      by simp [relTo, durLe, binding]⟩, fun c v _ h => by simp [binding, h],
      fun h => absurd (show rebootReq.ciaddr = 0 from rfl) h,
      fun _ b hb _ => by rw [active_db1] at hb; cases hb; rfl,
      fun _ _ => ⟨binding, active_db1, rfl⟩⟩, rfl, rfl, fun _ _ => Or.inl rfl⟩
  simp [ServerDb.active, db1, hk'] at hb

/-- Negative witness: without authority, a DHCPACK to the SELECTING request
of a client that holds 192.0.2.10 until 3600 moves the expiry to 7200. -/
theorem ack_extends_without_authority_neg :
    ¬ AckCommits cfgNA db1 db1Extended 0 iface request ack := by
  intro h
  obtain ⟨b', hb', -, -, -, -, -, -, hkeep, -⟩ := h.2.2.2.1
  have hk : cfgNA.key request iface = cfg.key request iface := rfl
  rw [hk] at hb' hkeep
  simp only [db1Extended, ↓reduceIte, Option.some.injEq] at hb'
  have := hkeep (fun h => h) binding active_db1 rfl
  rw [← hb'] at this
  simp [binding] at this

/-- Negative witness: without authority, a DHCPACK to an INIT-REBOOT from a
client that holds no lease leases 192.0.2.10 anew. -/
theorem ack_new_without_authority_neg :
    ¬ AckCommits cfgNA db0 db1 0 iface rebootReq ack := by
  intro h
  obtain ⟨b', -, -, -, -, -, -, -, -, hheld⟩ := h.2.2.2.1
  obtain ⟨b, hb, -⟩ := hheld (by decide +kernel) (fun h => h)
  simp [ServerDb.active, db0] at hb

/-! ## INIT-REBOOT for an address that is no longer the client's (`InitRebootNakShould`) -/

/-- Another client, holding 192.0.2.10 until 3600. -/
private def holder : ClientKey := .clientId [9]

/-- The client of `request` and `holder` both recorded at 192.0.2.10 until
3600 (as after the client's lease lapsed and the address went to
`holder`, on a clock read before the lapse). -/
private def dbTaken : ServerDb :=
  { db1 with binding := fun k =>
      if k = cfg.key request iface then some binding
      else if k = holder then some binding else none }

private theorem holder_ne : holder ≠ cfg.key request iface := by
  simp [holder, ServerConfig.key]

private theorem reboot_key_cfg : cfg.key rebootReq iface = cfg.key request iface := by
  decide +kernel

/-- Negative witness: the client's INIT-REBOOT asks for 192.0.2.10, which
another client holds; silence breaks the rule. -/
theorem init_reboot_taken_silent_neg :
    ¬ InitRebootNakShould cfg 0 iface dbTaken rebootReq none := by
  intro h
  unfold InitRebootNakShould at h
  rw [reboot_key_cfg] at h
  obtain ⟨m, hm⟩ := h (by decide +kernel) 0xC000020A (by decide +kernel)
    (Or.inr ⟨binding, by simp [dbTaken],
      fun ho => by simp [Binding.ownedElsewhere, binding, ltT] at ho,
      Or.inr (Or.inl fun hg => hg.2 holder holder_ne binding
        (by simp [ServerDb.active, dbTaken, holder_ne, binding, ltT]) rfl)⟩)
  cases hm

/-- Positive witness: a DHCPNAK to that request meets the rule. -/
theorem init_reboot_taken_nak_pos (m : Message) :
    InitRebootNakShould cfg 0 iface dbTaken rebootReq (some (.nak rebootReq, m)) :=
  fun _ _ _ _ => ⟨m, rfl⟩

/-- Positive witness: on a server with no authority over the address, an
expired binding is one "owned by another server" (RFC 2131 §3.2), and
silence to an INIT-REBOOT for another address meets the rule. -/
theorem init_reboot_owned_elsewhere_silent_pos :
    InitRebootNakShould cfgNA 7200 iface db1 rebootOther none := by
  intro _ r hr hcase
  have hr' : r = 0xC000020B := by
    have : rebootOther.requestedIp = some 0xC000020B := by decide +kernel
    rw [this] at hr; exact (Option.some.inj hr).symm
  subst hr'
  rcases hcase with hoff | ⟨b, hb, hown, -⟩
  · exact absurd (by unfold ServerConfig.onSubnet; decide +kernel) hoff
  · have hk : cfgNA.key rebootOther iface = cfg.key request iface := by decide +kernel
    rw [hk] at hb
    simp only [db1, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    exact absurd ⟨rfl, by simp [binding, ltT], fun h => h⟩ hown

/-! ## A SELECTING DHCPACK that asks for no lease keeps the expiry (`SelectingExpiryShould`) -/

/-- Positive witness: the client holding 192.0.2.10 until 3600 selects it
again without asking for a lease; the binding keeps 3600. -/
theorem selecting_keeps_expiry_pos :
    SelectingExpiryShould cfg 0 iface db1 request (some (.ackRequest request, ack)) db1 := by
  intro m b b' _ _ _ hb _ hb'
  rw [show cfg.key request iface = cfg.key request iface from rfl] at hb hb'
  rw [active_db1] at hb
  simp only [db1, ↓reduceIte, Option.some.injEq] at hb'
  cases hb
  rw [← hb']

/-- Negative witness: the same DHCPACK moving the expiry to 7200 breaks the
rule. -/
theorem selecting_extends_expiry_neg :
    ¬ SelectingExpiryShould cfg 0 iface db1 request (some (.ackRequest request, ack))
      db1Extended := by
  intro h
  have := h ack binding { binding with expiry := some 7200 } rfl (by decide +kernel)
    (by decide +kernel) active_db1 rfl (by simp [db1Extended])
  simp [binding] at this

/-! ## A new address is one no binding records (`OfferAddrShould`) -/

/-- Another client's released binding of 192.0.2.10. -/
private def dbReleased : ServerDb :=
  { db0 with binding := fun k =>
      if k = holder then some { binding with released := true } else none }

/-- The new client's key, as `OfferAddrShould` names it. -/
private abbrev newKey : ClientKey := ClientKey.scoped (cfg.subnetOf iface) discoverMessage.key

private theorem new_ne_holder : newKey ≠ holder := by simp [holder]

private theorem discover_none : discoverMessage.requestedIp = none := by decide +kernel

private theorem released_none : dbReleased.binding newKey = none := by
  simp [dbReleased, new_ne_holder]

private theorem released_active : dbReleased.active 0 newKey = none := by
  simp [ServerDb.active, released_none]

private theorem released_previous : dbReleased.previous 0 newKey = none := by
  simp [ServerDb.previous, released_none]

/-- Every binding of `dbReleased` holds 192.0.2.10. -/
private theorem released_addr (k : ClientKey) (b : Binding) (hb : dbReleased.binding k = some b) :
    b.addr = 0xC000020A := by
  by_cases hk : k = holder
  · simp only [dbReleased, hk, ↓reduceIte, Option.some.injEq] at hb
    rw [← hb]; rfl
  · simp [dbReleased, hk] at hb

/-- Positive witness: a new client is offered 192.0.2.11, which no binding
records. -/
theorem new_address_unrecorded_pos :
    OfferAddrShould cfg dbReleased 0 iface discoverMessage 0xC000020B := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [released_active] at hb
    cases hb
  · intro _ p hp
    rw [released_previous] at hp
    cases hp
  · intro _ _ r hr
    rw [discover_none] at hr
    cases hr
  · intro _ _ _
    trivial
  · intro _ _ _ _ k' b hb
    rw [released_addr k' b hb]
    decide

/-- Negative witness: offering the new client 192.0.2.10, which the other
client's released binding records, while 192.0.2.11 is free breaks the
rule. -/
theorem new_address_recorded_neg :
    ¬ OfferAddrShould cfg dbReleased 0 iface discoverMessage 0xC000020A := by
  intro h
  have hfree : ∃ p, (cfg.pool (cfg.subnetOf iface) p ∧ dbReleased.mayGive 0 newKey p) ∧
      ∀ k' b, dbReleased.binding k' = some b → b.addr ≠ p := by
    refine ⟨0xC000020B, ⟨trivial, id, fun k' _ b hb => ?_⟩, fun k' b hb => ?_⟩
    · have hk : dbReleased.binding k' = some b := by
        unfold ServerDb.active at hb
        split at hb
        · rename_i b0 hb0
          split at hb
          · cases hb; exact hb0
          · cases hb
        · cases hb
      rw [released_addr k' b hk]
      decide
    · rw [released_addr k' b hb]
      decide
  have := h.2.2.2.2 released_active (fun p hp => by rw [released_previous] at hp; cases hp)
    (fun r hr => by rw [discover_none] at hr; cases hr) hfree holder
    { binding with released := true } (by simp [dbReleased])
  exact this rfl

/-! ## T1 and T2 out of order: the lease is taken with the defaults (§4.4.5)

Weakened: stricter-than-RFC check removed. The positive witness: an ACK of a
1000-second lease with T1 900 s after T2 800 s gives a lease with the default
T1 (500 s) and the server's T2. The negatives: the server's out-of-order T1
and T2 are no lease, and after the fallback T1 and T2 never pass the expiry
(`leaseFrom_timers_within`). A zero-second lease is taken with its timers at
its expiry, which has come. -/

private def misAck : Message :=
  { ack with opts := collect [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 3, 232]),
    (58, [0, 0, 3, 132]), (59, [0, 0, 3, 32])] }

private def zeroLeaseAck : Message :=
  { ack with opts := collect [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 0, 0])] }

private def misLease : Lease :=
  { addr := 0xC000020A, server := 0xC0000201, t1 := some 500000, t2 := some 800000,
    expiry := some 1000000 }

private def zeroLease : Lease :=
  { addr := 0xC000020A, server := 0xC0000201, t1 := some 0, t2 := some 0, expiry := some 0 }

private theorem misAck_d51 : misAck.durationOpt 51 = some (.seconds 1000) := by decide +kernel
private theorem misAck_d58 : misAck.durationOpt 58 = some (.seconds 900) := by decide +kernel
private theorem misAck_d59 : misAck.durationOpt 59 = some (.seconds 800) := by decide +kernel

/-- Positive: out-of-order T1 and T2 are taken, T1 the default. -/
theorem misordered_timers_taken_with_defaults_pos :
    LeaseFrom 0 misAck misLease := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_, ⟨.seconds 1000, misAck_d51, ?_,
    fun h => (by cases h), ?_⟩, by decide +kernel⟩
  · rw [misAck_d51]; rfl
  · intro hok
    rw [givenTimer, givenTimer, misAck_d58, misAck_d59] at hok
    simp [LeaseTimesOk, ltT, misLease] at hok
  · left; simp [LeaseTimesOk, ltT, misLease]

/-- Negative: the server's out-of-order T1 and T2 are no lease. -/
theorem misordered_timers_as_sent_neg :
    ¬ LeaseFrom 0 misAck { misLease with t1 := some 900000 } := by
  intro h
  obtain ⟨-, -, -, -, ⟨d, hd, -, -, hord⟩, -⟩ := h
  rw [misAck_d51] at hd
  cases hd
  simp [LeaseTimesOk, ltT, defaultTimer, misLease] at hord

/-- Negative: after the fallback T1 and T2 never pass the expiry. -/
theorem fallback_timers_within_lease_neg (l : Lease) (h : LeaseFrom 0 misAck l) :
    (∀ x, l.t1 = some x → x ≤ 1000000) ∧ (∀ x, l.t2 = some x → x ≤ 1000000) := by
  have he : l.expiry = some 1000000 := by
    have h4 := h.2.2.2.1
    rw [misAck_d51] at h4
    exact h4
  exact leaseFrom_timers_within h he

/-- Positive: a zero-second lease is taken, its timers at its expiry. -/
theorem zero_lease_taken_expired_pos :
    LeaseFrom 0 zeroLeaseAck zeroLease := by
  have h51 : zeroLeaseAck.durationOpt 51 = some (.seconds 0) := by decide +kernel
  have h58 : zeroLeaseAck.durationOpt 58 = none := by decide +kernel
  have h59 : zeroLeaseAck.durationOpt 59 = none := by decide +kernel
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_, ⟨.seconds 0, h51, ?_,
    fun h => (by cases h), ?_⟩, by decide +kernel⟩
  · rw [h51]; rfl
  · intro _
    exact ⟨fun _ h => (by rw [h58] at h; cases h), fun _ h => (by rw [h59] at h; cases h)⟩
  · right; refine ⟨?_, rfl, rfl⟩
    simp [LeaseTimesOk, ltT, defaultTimer, zeroLease]

#print axioms decline_own_pos
#print axioms decline_stranger_neg
#print axioms init_reboot_taken_silent_neg
#print axioms init_reboot_taken_nak_pos
#print axioms init_reboot_owned_elsewhere_silent_pos
#print axioms selecting_keeps_expiry_pos
#print axioms selecting_extends_expiry_neg
#print axioms new_address_unrecorded_pos
#print axioms new_address_recorded_neg
#print axioms ack_without_authority_pos
#print axioms ack_extends_without_authority_neg
#print axioms ack_new_without_authority_neg
#print axioms misordered_timers_taken_with_defaults_pos
#print axioms misordered_timers_as_sent_neg
#print axioms fallback_timers_within_lease_neg
#print axioms zero_lease_taken_expired_pos

/-! ## The address check after a DHCPACK, `begin`, and the server identifier

RFC 2131 §3.1 step 5 and §4.4.1: the client checks the address of a DHCPACK
before it uses it (`ClientState.checking`, `ackCheck`, `checkClear`,
`checkInUse`, `checkExpire`, `checkDiscard`); nothing is retransmitted while
it does (`retryWaiting`, the `checking = none` premise of the
retransmissions and give-ups). §4.4.1 and §4.4.2: the client begins in INIT
or INIT-REBOOT before it sends (`begin`). §4.1: the server identifier of a
lease is a host address (`LeaseFrom`). -/

/-- REQUESTING with the DHCPACK's lease under check. -/
private def s3c : ClientState := { s3 with checking := some lease }

/-- A DHCPACK naming the limited broadcast address as its server. -/
private def bcastAck : Message :=
  { ack with opts := collect [(53, [5]), (54, [255, 255, 255, 255]), (51, [0, 0, 14, 16])] }

/-- A client that a DHCPNAK refused the lease's address in REBOOTING. -/
private def sRefused : ClientState := { s0 with noReuse := [lease.addr] }

/-- ackCheck positive: the matching DHCPACK in REQUESTING starts the check of
its lease. -/
theorem ack_check_pos :
    ClientStep s3 (.recv ack false 300) { s3 with checking := some lease } [] :=
  ClientStep.ackCheck s3 ack false 300 lease (Or.inl rfl) rfl ack_matches (by decide +kernel)
    ack_lease (by decide +kernel) (fun h => by cases h)

/-- ackCheck negative: a DHCPACK whose lease is already over cannot start a
check (§3.7, §4.4.5): at the expiry no step from REQUESTING holds the lease
for checking. -/
theorem ack_check_expired_neg :
    ¬ ClientStep s3 (.recv ack false 3600000) { s3 with checking := some lease } [] := by
  intro h
  cases h with
  | ackCheck =>
    -- The held lease is `lease`, whose expiry is the 3600 s of the DHCPACK:
    -- the premise `ltT (some 3600000) lease.expiry = true` is false.
    rename_i h2
    exact absurd h2 (by decide)

/-- checkClear positive: the check found the address free; the client binds,
and the offers of the finished exchange are gone. -/
theorem check_clear_pos :
    ∃ s', ClientStep s3c (.checked false 400) s' [] ∧ s'.phase = .bound ∧
      s'.lease = some lease ∧ s'.checking = none ∧ s'.offers = [] ∧ s'.chosen = none :=
  ⟨_, ClientStep.checkClear s3c lease 400 (Or.inl rfl) rfl (by decide), rfl, rfl, rfl, rfl,
    rfl⟩

/-- BOUND after the check of `s3c`, still holding the finished exchange's
offers and chosen offer. -/
private def s3cKept : ClientState :=
  { s3c with phase := .bound, lease := some lease, remembered := some lease, checking := none,
             noReuse := s3c.noReuse.filter (· ≠ lease.addr) }

/-- checkClear negative: a bind after the check that keeps the offers and the
chosen offer of the finished exchange is no step. -/
theorem check_clear_keeps_offers_neg :
    ¬ ClientStep s3c (.checked false 400) s3cKept [] := by
  intro h
  generalize hs' : s3cKept = s' at h
  cases h with
  | checkClear l _ _ _ _ =>
    have h := congrArg ClientState.offers hs'
    simp [s3cKept, s3c, s3, s2, s1] at h

/-- checkClear negative: with no lease under check, a clear result binds
nothing. -/
theorem check_clear_unheld_neg : ∀ s', ¬ ClientStep s3 (.checked false 400) s' [] := by
  intro s' h
  cases h with
  | checkClear l _ _ hc _ =>
    have e : s3.checking = none := rfl
    rw [e] at hc
    cases hc

/-- checkInUse positive: the address is in use; the client sends the
DHCPDECLINE and goes to INIT. -/
theorem check_in_use_pos :
    ∃ s', ClientStep s3c (.checked true 400) s'
        [(.decline lease.addr lease.server, discoverMessage)] ∧ s'.phase = .init :=
  ⟨_, ClientStep.checkInUse s3c lease 400 discoverMessage (Or.inl rfl) rfl, rfl⟩

/-- checkInUse negative: no DHCPDECLINE without a lease under check. -/
theorem check_in_use_unheld_neg :
    ∀ s' d, ¬ ClientStep s3 (.checked true 400) s' [(.decline lease.addr lease.server, d)] := by
  intro s' d h
  generalize hout : [(ClientSend.decline lease.addr lease.server, d)] = out at h
  cases h with
  | checkInUse =>
    rename_i hc
    have e : s3.checking = none := rfl
    rw [e] at hc
    cases hc

/-- checkExpire positive: the lease under check ends; the client restarts. -/
theorem check_expire_pos :
    ∃ s', ClientStep s3c (.expire 3600000) s' [] ∧ s'.phase = .init ∧ s'.checking = none :=
  ⟨_, ClientStep.checkExpire s3c lease 3600000 (Or.inl rfl) rfl (by decide), rfl, rfl⟩

/-- checkExpire negative: before its expiry the lease under check does not
end. -/
theorem check_expire_early_neg : ∀ s', ¬ ClientStep s3c (.expire 400) s' [] := by
  intro s' h
  cases h with
  | expire _ _ hp _ _ =>
    have e : s3c.phase = .requesting := rfl
    rw [e] at hp
    rcases hp with hp | hp | hp <;> cases hp
  | checkExpire l _ _ hc hx =>
    have e : s3c.checking = some lease := rfl
    rw [e] at hc
    cases hc
    exact absurd hx (by decide)

/-- checkDiscard positive: while checking, a second matching DHCPACK is
discarded. -/
theorem check_discard_pos : ClientStep s3c (.recv ack false 500) s3c [] :=
  ClientStep.checkDiscard s3c ack false 500 (Or.inl rfl) rfl ack_matches (by decide +kernel)

/-- checkDiscard negative: with no lease under check, the matching usable
DHCPACK is not discarded. -/
theorem check_discard_unheld_neg : ¬ ClientStep s3 (.recv ack false 300) s3 [] := by
  intro h
  rcases usable_ack_binds (Or.inl rfl) ack_matches (by decide +kernel) ack_lease
      (by decide +kernel) rfl h with ⟨hp, -⟩ | ⟨-, -, l', hc, -⟩
  · exact absurd hp (by decide)
  · have e : s3.checking = none := rfl
    rw [e] at hc
    cases hc

/-- retryWaiting positive: REQUESTING with no check waits for an answer. -/
theorem retry_waiting_pos : s3.retryWaiting = true := by decide

/-- retryWaiting negative: a DHCPACK under check has answered the request. -/
theorem retry_waiting_checking_neg : s3c.retryWaiting = false := by decide

/-- The retransmission premise positive: REQUESTING with no check
retransmits its DHCPREQUEST. -/
theorem retransmit_request_pos :
    ∃ s', ClientStep s3 (.retransmit 5000) s'
      [(.requestSelecting offer s3.discoverSecs limitedBroadcast true, request)] :=
  ⟨_, ClientStep.retransmitRequest s3 offer 5000 limitedBroadcast request rfl rfl (Or.inl rfl) rfl⟩

/-- The retransmission premise negative: no DHCPREQUEST is retransmitted while
the DHCPACK's address is checked. -/
theorem retransmit_request_checking_neg :
    ∀ s', ¬ ClientStep s3c (.retransmit 5000) s'
      [(.requestSelecting offer s3.discoverSecs limitedBroadcast true, request)] := by
  intro s' h
  cases h with
  | retransmitRequest _ _ _ _ _ _ _ hc =>
    have e : s3c.checking = some lease := rfl
    rw [e] at hc
    cases hc

/-- The give-up premise positive: REQUESTING after a broadcast, with no check,
gives up. -/
theorem give_up_pos : ∃ s', ClientStep s3 (.giveUp 60000) s' [] :=
  ⟨_, ClientStep.giveUp s3 60000 (Or.inl rfl) (by decide) rfl⟩

/-- The give-up premise negative: no give-up while the DHCPACK's address is
checked. -/
theorem give_up_checking_neg : ∀ s', ¬ ClientStep s3c (.giveUp 60000) s' [] := by
  intro s' h
  cases h with
  | giveUp _ _ _ hc =>
    have e : s3c.checking = some lease := rfl
    rw [e] at hc
    cases hc
  | giveUpKeep _ _ hp _ _ _ _ =>
    have e : s3c.phase = .requesting := rfl
    rw [e] at hp
    cases hp
  | informGiveUp _ hp _ =>
    have e : s3c.phase = .requesting := rfl
    rw [e] at hp
    cases hp

/-- begin positive: a bound client begins again in INIT-REBOOT with its lease
remembered, and stops using the address. -/
theorem begin_pos :
    ∃ s', ClientStep s4 (.begin (some lease) 500) s' [] ∧ s'.phase = .initReboot ∧
      s'.lease = none ∧ s'.remembered = some lease :=
  ⟨_, ClientStep.begin s4 (some lease) 500 (fun l hl => by
      cases hl
      exact ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩), rfl, rfl, rfl⟩

/-- begin negative: an address a DHCPNAK took is not remembered again (§3.2
step 3). -/
theorem begin_refused_neg : ∀ s', ¬ ClientStep sRefused (.begin (some lease) 0) s' [] := by
  intro s' h
  cases h with
  | begin _ _ hr => exact (hr lease rfl).2 (by decide)

/-- LeaseFrom positive: the DHCPACK of server 192.0.2.1 gives the lease. -/
theorem lease_from_host_pos : LeaseFrom 0 ack lease :=
  (leaseFromWithMin_zero_iff _ _ _).mp ack_lease.1

/-- LeaseFrom negative: a DHCPACK naming 255.255.255.255 as its server gives no
lease (§4.1: unicast requests go to the server identifier). -/
theorem lease_from_broadcast_server_neg : ∀ l, ¬ LeaseFrom 0 bcastAck l := by
  intro l h
  have hsid : bcastAck.serverId = some 0xFFFFFFFF := by decide +kernel
  have e : l.server = 0xFFFFFFFF := by
    have := h.2.1
    rw [hsid] at this
    exact (Option.some.inj this).symm
  have hh := h.2.2.2.2.2
  rw [e] at hh
  exact absurd hh (by decide)

#print axioms ack_check_pos
#print axioms ack_check_expired_neg
#print axioms check_clear_pos
#print axioms check_clear_keeps_offers_neg
#print axioms check_clear_unheld_neg
#print axioms check_in_use_pos
#print axioms check_in_use_unheld_neg
#print axioms check_expire_pos
#print axioms check_expire_early_neg
#print axioms check_discard_pos
#print axioms check_discard_unheld_neg
#print axioms retry_waiting_pos
#print axioms retry_waiting_checking_neg
#print axioms retransmit_request_pos
#print axioms retransmit_request_checking_neg
#print axioms give_up_pos
#print axioms give_up_checking_neg
#print axioms begin_pos
#print axioms begin_refused_neg
#print axioms lease_from_host_pos
#print axioms lease_from_broadcast_server_neg

/-! ## The lease counts from the selected DHCPREQUEST (RFC 2131 §4.4.1)

§4.4.1: the client sends the DHCPREQUEST of SELECTING, and "The client
records the lease expiration time as the sum of the time at which the
original request was sent and the duration of the lease from the DHCPACK
message"; §4.4.5 times a renewal's lease from "the time at which the client
sent the DHCPREQUEST message". Here the DHCPDISCOVER goes at 0 ms and the
selection at 200 ms. -/

/-- REQUESTING after the selection at 200 ms. -/
private def selLate : ClientState :=
  { s2 with phase := .requesting, chosen := some offer, xid := request.xid, sentAt := 200,
            unicastLeft := 0, lastDst := s2.discoverDst,
            broadcastTried := s2.discoverDst == limitedBroadcast }

/-- The one-hour lease of the DHCPACK, counted from the DHCPREQUEST at 200 ms. -/
private def leaseLate : Lease :=
  { lease with t1 := some 1800200, t2 := some 3150200, expiry := some 3600200 }

/-- Positive: the selection at 200 ms records 200 ms, and the DHCPACK's lease
counts from it. -/
theorem select_records_request_time_pos :
    ClientStep s2 (.select offer 200) selLate
        [(.requestSelecting offer s2.discoverSecs s2.discoverDst false, request)] ∧
      selLate.LeaseOf ack leaseLate := by
  refine ⟨ClientStep.select s2 offer 200 0 request rfl (by simp [s2]) offer_selectable, ?_⟩
  have h51 : ack.durationOpt 51 = some (.seconds 3600) := by decide +kernel
  have h58 : ack.durationOpt 58 = none := by decide +kernel
  have h59 : ack.durationOpt 59 = none := by decide +kernel
  refine ⟨(leaseFromWithMin_zero_iff _ _ _).mpr ⟨rfl, by decide +kernel, by decide +kernel, ?_,
    leaseTimers_of_ordered h51 h58 h59 (fun h => by cases h) (Or.inl ⟨rfl, rfl⟩),
    by decide +kernel⟩, rfl⟩
  rw [h51]; rfl

/-- A selection records its own time as the time the lease counts from. -/
private theorem select_sentAt {s s' : ClientState} {o : Message} {now : Nat}
    {out : List (ClientSend × Message)} (h : ClientStep s (.select o now) s' out) :
    s'.sentAt = now ∧ s'.minLease = s.minLease := by
  cases h; exact ⟨rfl, rfl⟩

/-- Negative: after the selection at 200 ms, the lease counted from the
DHCPDISCOVER at 0 ms is not the DHCPACK's. -/
theorem select_discover_anchored_neg :
    ∀ s', ClientStep s2 (.select offer 200) s'
        [(.requestSelecting offer s2.discoverSecs s2.discoverDst false, request)] →
      ¬ s'.LeaseOf ack lease := by
  intro s' h hl
  have h51 : ack.durationOpt 51 = some (.seconds 3600) := by decide +kernel
  have h4 := hl.1.2.2.2.1
  have ⟨hsent, hmin⟩ := select_sentAt h
  rw [h51, hsent, hmin] at h4
  simp [lease, s2] at h4
  omega

#print axioms select_records_request_time_pos
#print axioms select_discover_anchored_neg

/-! ## Minimum lease floor profile clause (`LeaseFromWithMin`) -/

private def flooredZeroLease : Lease :=
  { zeroLease with t1 := some 10000, t2 := some 17500, expiry := some 20000 }

/-- Positive: with floor 0, `LeaseFromWithMin` accepts the RFC 2131 zero-second lease. -/
theorem zero_lease_with_min_zero_pos :
    LeaseFromWithMin 0 0 zeroLeaseAck zeroLease :=
  (leaseFromWithMin_zero_iff 0 zeroLeaseAck zeroLease).mpr zero_lease_taken_expired_pos

/-- Positive: with a 20 s floor, a zero-second lease is raised to 20 000 ms
with default timers T1 = 10 000 ms and T2 = 17 500 ms. -/
theorem zero_lease_raised_to_floor_pos :
    LeaseFromWithMin 20 0 zeroLeaseAck flooredZeroLease := by
  have h51 : zeroLeaseAck.durationOpt 51 = some (.seconds 0) := by decide +kernel
  have h58 : zeroLeaseAck.durationOpt 58 = none := by decide +kernel
  have h59 : zeroLeaseAck.durationOpt 59 = none := by decide +kernel
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_, ⟨.seconds 0, h51, ?_,
    fun h => (by cases h), ?_⟩, by decide +kernel⟩
  · rw [h51]; rfl
  · intro _
    exact ⟨fun _ h => (by rw [h58] at h; cases h), fun _ h => (by rw [h59] at h; cases h)⟩
  · left
    exact Or.inl ⟨rfl, rfl⟩

/-- Negative: with a 20 s floor, keeping expiry = 0 for a zero-second lease fails
`LeaseFromWithMin 20`. -/
theorem zero_lease_unraised_under_floor_neg :
    ¬ LeaseFromWithMin 20 0 zeroLeaseAck zeroLease := by
  intro h
  have h51 : zeroLeaseAck.durationOpt 51 = some (.seconds 0) := by decide +kernel
  have hexp := leaseFromWithMin_expiry_of_lt 20 0 0 zeroLeaseAck zeroLease h h51 (by decide)
  simp [zeroLease] at hexp

#print axioms zero_lease_with_min_zero_pos
#print axioms zero_lease_raised_to_floor_pos
#print axioms zero_lease_unraised_under_floor_neg

end SpecTests
end Dhcp
