import DhcpBehavior
import DhcpRun
import DhcpServerRun
import DhcpLiveRun
import DhcpServerImplCounter
import DhcpServerProofs
import DhcpConformsCheck

/-!
# Positive and negative spec-fix witnesses (Round 1 RFC Spec Audit)

For every Critical (`C1`–`C8`) and Moderate (`M1`–`M7`) finding from
`dhcp-round1.md` (plus minor findings `m1`, `m2`, `m5`), this file provides:
1. A **positive witness**: a concrete valid RFC scenario satisfies the updated
   spec predicate (proving no deadlock / unsatisfiability).
2. A **negative witness**: a concrete RFC-violating scenario (the auditor's
   counterexample) is rejected (`¬ Spec badScenario`, proving no vacuity /
   operator-precedence bug).

Zero `sorry`, zero `axiom`, zero `native_decide`/`bv_decide`.
-/

namespace Dhcp
namespace SpecTests

open Examples
open Run

/-! ## C1: `ServerConfig.choices` with per-subnet / per-client parameters requested in Option 55 -/

private def c1Cfg : ServerConfig :=
  { cfg with
    perSubnet := fun net c => if net == 0xC0000200 && c == 3 then some [192, 0, 2, 1] else none }

private def c1Req : Message :=
  { discoverMessage with opts := collect [(53, [1]), (55, [3])] }

/-- C1 positive: requesting option 3 selects the subnet router `192.0.2.1`. -/
theorem c1_pos :
    c1Cfg.SelectOk none 0xC0000201 c1Req
      (fun c => if c == 3 then some [192, 0, 2, 1] else none) := by
  intro c
  by_cases h3 : c = 3
  · subst h3
    have hreq : c1Req.requests 3 = true := by decide +kernel
    have h60 : c1Req.opts 60 = none := by decide +kernel
    simp [ServerConfig.choices, ServerConfig.configured, c1Cfg, cfg, hreq, h60]
  · have hreq : c1Req.requests c = false := by
      unfold Message.requests Message.prl
      rw [show c1Req.opts 55 = some [3] by decide +kernel]
      simp [h3]
    have h60 : c1Req.opts 60 = none := by decide +kernel
    simp [ServerConfig.choices, ServerConfig.later, c1Cfg, cfg, hreq, h60, h3]

/-- C1 negative: omitting the configured subnet router when requested in Option 55 is rejected. -/
theorem c1_neg : ¬ c1Cfg.SelectOk none 0xC0000201 c1Req (fun _ => none) := by
  intro h
  have h3 := h 3
  have hreq : c1Req.requests 3 = true := by decide +kernel
  have h60 : c1Req.opts 60 = none := by decide +kernel
  simp [ServerConfig.choices, ServerConfig.configured, c1Cfg, cfg, hreq, h60] at h3

/-! ## C2: CIDR `legalBroadcast` (RFC 1812 §4.2.2.11, RFC 2132 §5.3) -/

/-- C2 positive: `10.0.0.255/24`, `10.255.255.255/24` (directed broadcast of `10.255.255.0/24`),
`192.168.1.127/25`, and `192.168.1.3/30` are legal broadcasts. -/
theorem c2_pos :
    legalBroadcast (some 0xFFFFFF00) 0x0A0000FF = true ∧
    legalBroadcast (some 0xFFFFFF00) 0x0AFFFFFF = true ∧
    legalBroadcast (some 0xFFFFFF80) 0xC0A8017F = true ∧
    legalBroadcast (some 0xFFFFFFFC) 0xC0A80103 = true := by
  decide

/-- C2 negative (D6 fix): each rejected address passes `hostAddress` so it specifically
exercises `legalBroadcast`'s broadcast/host-field check: `10.0.0.10/24` (unicast host),
`192.168.1.0/25` (all-zeros host field), `192.168.1.126/25` (non-all-ones host bits),
and `192.168.1.1/31` (fewer than two host bits). -/
theorem c2_neg :
    (hostAddress 0x0A00000A = true ∧ legalBroadcast (some 0xFFFFFF00) 0x0A00000A = false) ∧
    (hostAddress 0xC0A80100 = true ∧ legalBroadcast (some 0xFFFFFF80) 0xC0A80100 = false) ∧
    (hostAddress 0xC0A8017E = true ∧ legalBroadcast (some 0xFFFFFF80) 0xC0A8017E = false) ∧
    (hostAddress 0xC0A80101 = true ∧ legalBroadcast (some 0xFFFFFFFE) 0xC0A80101 = false) := by
  decide

/-! ## C3: `ServerStep` for `DHCPDECLINE`/`DHCPRELEASE` checks Option 54 (`serverId`) -/

private def otherDecline : Message :=
  { discoverMessage with
    opts := collect [(53, [4]), (50, [192, 0, 2, 50]), (54, [192, 0, 2, 2])] }

/-- C3 positive: a server NOT named in `DHCPDECLINE`'s Option 54 leaves its DB untouched. -/
theorem c3_pos : ServerStep self cfg 0 iface db0 otherDecline none db0 := by
  unfold ServerStep
  rw [show otherDecline.op = .bootRequest from rfl,
      show otherDecline.msgType = some .decline by decide +kernel]
  refine ⟨rfl, ?_⟩
  rw [show otherDecline.serverId = some 0xC0000202 by decide +kernel]
  exact ⟨fun h => absurd h (by unfold self; decide), fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- C3 negative: a server NOT named in `DHCPDECLINE`'s Option 54 MUST NOT poison its DB. -/
theorem c3_neg :
    ¬ ServerStep self cfg 0 iface db0 otherDecline none
        { db0 with unavailable := fun a => a = 0xC0000232 } := by
  intro h
  unfold ServerStep at h
  rw [show otherDecline.op = .bootRequest from rfl,
      show otherDecline.msgType = some .decline by decide +kernel] at h
  have h2 := h.2
  rw [show otherDecline.serverId = some 0xC0000202 by decide +kernel] at h2
  have hsame := h2.2 (by unfold self; decide)
  have heq := congrFun hsame.2.1 0xC0000232
  simp [db0] at heq

/-! ## C4: Relayed `DHCPNAK` (`giaddr ≠ 0`) MUST set broadcast bit regardless of `isInitRebootRequest` -/

private def relayedSelectingReq : Message :=
  { discoverMessage with
    giaddr := 0xC6336401, broadcast := false,
    opts := collect [(53, [3]), (50, [198, 51, 100, 10]), (54, [192, 0, 2, 1])] }

private def relayedNak (bc : Bool) : Message :=
  { relayedSelectingReq with
    op := .bootReply, broadcast := bc, yiaddr := 0, siaddr := 0, ciaddr := 0,
    opts := collect [(53, [6]), (54, [192, 0, 2, 1])] }

/-- C4 positive: a relayed `SELECTING` `DHCPNAK` with `broadcast = true` satisfies `ServerSendMust`. -/
theorem c4_pos : ServerSendMust self (.nak relayedSelectingReq) (relayedNak true) := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, Or.inl rfl, ?_, rfl, rfl,
    by decide +kernel, ?_, ?_, ⟨0xC0000201, by decide +kernel, rfl⟩, trivial⟩
  · show (if (true && relayedSelectingReq.giaddr != 0) = true then _ else _)
    decide
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    change relayedSelectingReq.opts 61 = some id at h
    have h61 : relayedSelectingReq.opts 61 = none := by decide +kernel
    rw [h61] at h; cases h

/-- C4 negative: a relayed `SELECTING` `DHCPNAK` with `broadcast = false` fails `ServerSendMust`. -/
theorem c4_neg : ¬ ServerSendMust self (.nak relayedSelectingReq) (relayedNak false) := by
  intro h
  have hbc : (relayedNak false).broadcast = true := h.2.2.2.2.2.2.2.2.2.2.1
  exact absurd hbc (by decide)

/-! ## C5: Clearing `remembered` on `release`/`expire` and `hostAddress` guard on `inform` -/

private def sReleased : ClientState :=
  { s4 with phase := .init, lease := none, remembered := none, chosen := none }

/-- C5 positive: `ClientStep.release` clears `remembered`, and `inform` accepts a host address. -/
theorem c5_pos :
    ClientStep s4 (.release 100000) sReleased
      [(.release lease.addr lease.server, extendMsg)] ∧
    ClientStep s0 (.startInform 0xC000020A 0)
      { s0 with phase := .informing, xid := discoverMessage.xid, sentAt := 0,
                processStartedAt := 0, informAddr := some 0xC000020A,
                lease := none, remembered := none, chosen := none, offers := [],
                unicastLeft := 0, lastDst := limitedBroadcast, broadcastTried := true }
      [(.inform 0xC000020A, discoverMessage)] :=
  ⟨ClientStep.release s4 lease 100000 extendMsg (Or.inl rfl) rfl,
   ClientStep.inform s0 0xC000020A 0 limitedBroadcast 0 discoverMessage (by decide)⟩

/-- C5 negative: after `release`, `ClientStep.reboot` cannot reuse the released lease, and `inform` rejects `0.0.0.0`. -/
theorem c5_neg :
    (∀ s' out, ¬ ClientStep sReleased (.boot (some lease) 200000) s' out) ∧
    (∀ s' out, ¬ ClientStep s0 (.startInform 0 0) s' out) := by
  refine ⟨fun s' out h => ?_, fun s' out h => ?_⟩
  · cases h with
    | reboot _ _ _ _ _ _ hrem => simp [sReleased] at hrem
  · cases h with
    | inform _ _ _ _ _ hhost => exact absurd hhost (by decide)

/-! ## C6: `BackoffMust` rejects 0-ms flood and sub-millisecond caps while accepting `Dhcp.Run.pol` -/

private def floodPol : Backoff := fun k w =>
  if w == 0 then 2 ^ 32 * (4000 * 2 ^ min k 4) else 0

/-- C6 positive: the concrete exponential backoff `Dhcp.Run.pol` satisfies `BackoffMust`. -/
theorem c6_pos : BackoffMust pol := pol_random.1

/-- C6 negative: the 0-ms retry-storm spike `floodPol` fails `BackoffMust`. -/
theorem c6_neg : ¬ BackoffMust floodPol := by
  rintro ⟨cap, base, num, den, jMax, hbase, hcap, _, _, _, hjlt, hpt, _, _, _⟩
  have h0 := (hpt 0 1).1
  simp only [floodPol, show ((1 : UInt32) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
    Nat.pow_zero, Nat.mul_one, Nat.div_one] at h0
  cases cap with
  | none => simp at h0; omega
  | some c =>
    have hc := hcap c rfl
    simp only [Option.getD_some] at h0
    have hle : base ≤ c := by omega
    rw [Nat.min_eq_left hle] at h0
    omega

/-! ## C7: `ServerStep` and `AckCommits` reject off-subnet / non-pool allocations and unknown INIT-REBOOT ACKs -/

private def offSubnetInitReboot : Message :=
  { discoverMessage with
    opts := collect [(53, [3]), (50, [10, 99, 99, 99])] }

private def offSubnetAck : Message :=
  { discoverMessage with
    op := .bootReply, yiaddr := 0x0A636363,
    opts := collect [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16])] }

/-- C7 positive: on-subnet pool allocation in `server_acks` satisfies `ServerStep`. -/
theorem c7_pos : ServerStep self cfg 0 iface db0 request (some (.ackRequest request, ack)) db1 :=
  server_acks.1

/-- C7 negative (D6 fix): ACKing a *known* client's off-subnet `INIT-REBOOT` for
`10.99.99.99` satisfies the known-client record check (`db1.binding k = some binding`)
and fails specifically at `AckCommits`'s `cfg.onSubnet` check. -/
theorem c7_neg :
    db1.binding (cfg.key offSubnetInitReboot iface) = some binding ∧
    ∀ db', ¬ ServerStep self cfg 0 iface db1 offSubnetInitReboot
      (some (.ackRequest offSubnetInitReboot, offSubnetAck)) db' := by
  have hkey : cfg.key offSubnetInitReboot iface = cfg.key request iface := by decide +kernel
  refine ⟨by simp [db1, hkey], fun db' h => ?_⟩
  unfold ServerStep at h
  rw [show offSubnetInitReboot.op = .bootRequest from rfl,
      show offSubnetInitReboot.msgType = some .request by decide +kernel] at h
  dsimp only at h
  rw [show offSubnetInitReboot.has 54 = false by decide +kernel] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rcases h.2 with ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨m0, hm0, _, hack⟩
  · cases h0
  · cases h0
  · simp only [Option.some.injEq, Prod.mk.injEq] at hm0
    obtain ⟨_, rfl⟩ := hm0
    have hsub : cfg.onSubnet (netOf offSubnetInitReboot iface) offSubnetAck.yiaddr := hack.1
    exact absurd hsub (by unfold ServerConfig.onSubnet cfg netOf offSubnetInitReboot offSubnetAck iface; decide +kernel)

/-! ## C8: Malformed Option 54/51 handling & post-1997 IANA options in Option 55 (`Kind.decode .codes`) -/

private def badOpt54Req : Message :=
  { discoverMessage with opts := collect [(53, [3]), (54, [1, 2])] }

/-- C8 positive: Option 55 carrying modern IANA options `[1, 3, 6, 81, 114, 119, 121]` decodes cleanly. -/
theorem c8_pos :
    (Kind.codes.decode [1, 3, 6, 81, 114, 119, 121]).isSome = true := by
  decide

/-- C8 negative: PAD (0) / END (255) in Option 55 are rejected, and malformed Option 54 cannot be ACKed. -/
theorem c8_neg :
    (Kind.codes.decode [1, 0, 3]).isNone = true ∧
    (Kind.codes.decode [1, 255]).isNone = true ∧
    ∀ db', ¬ ServerStep self cfg 0 iface db0 badOpt54Req
      (some (.ackRequest badOpt54Req, ack)) db' := by
  refine ⟨by decide, by decide, fun db' h => ?_⟩
  unfold ServerStep at h
  rw [show badOpt54Req.op = .bootRequest from rfl,
      show badOpt54Req.msgType = some .request by decide +kernel] at h
  dsimp only at h
  rw [show badOpt54Req.has 54 = true by decide +kernel,
      show badOpt54Req.serverId = none by decide +kernel] at h
  simp only [↓reduceIte] at h
  cases h.1

/-! ## M1: `ServerSendMust` allows zeroing MBZ `reservedFlags` (RFC 2131 §2) -/

private def informMbZ : Message := { informMsg with reservedFlags := 1 }

/-- M1 positive: server zeroing `reservedFlags` in reply to `flags = 0x0001` satisfies `ServerSendMust`. -/
theorem m1_pos : ServerSendMust self (.ackInform informMbZ) informAck := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, trivial, Or.inl rfl, ?_,
    rfl, rfl, by decide +kernel, ?_, ?_, ⟨0xC0000201, by decide +kernel, rfl⟩, trivial⟩
  · show (if (false && informMbZ.giaddr != 0) = true then _ else _)
    exact rfl
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · intro id h
    change informMbZ.opts 61 = some id at h
    rw [show informMbZ.opts 61 = none by decide +kernel] at h
    cases h

/-- M1 negative: server inventing an unrelated non-zero `reservedFlags := 2` fails `ServerSendMust`. -/
theorem m1_neg : ¬ ServerSendMust self (.ackInform informMbZ) { informAck with reservedFlags := 2 } := by
  intro h
  have hrf : (2 : UInt16) = 0 ∨ (2 : UInt16) = 1 := h.2.2.2.2.2.2.2.2.2.1
  rcases hrf with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

/-! ## M2: `ClientStep.ackDecline` requires a coherent `LeaseOf` (rejects `yiaddr = 0.0.0.0`) -/

private def zeroAck : Message :=
  { ack with yiaddr := 0, opts := collect [(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16])] }

/-- M2 positive: a valid matching ACK whose address is in use takes `ClientStep.ackDecline`. -/
theorem m2_pos :
    ClientStep s3 (.recv ack true 300)
      { s3 with phase := .init, lease := none, remembered := none, chosen := none, offers := [] }
      [(.decline ack.yiaddr 0xC0000201, discoverMessage)] :=
  ClientStep.ackDecline s3 ack 300 0xC0000201 discoverMessage
    (Or.inl rfl) ack_matches (by decide +kernel) ⟨lease, ack_lease⟩ (by decide +kernel)

/-- M2 negative (D6 fix): an ACK carrying valid option 51 (lease time 3600 s) and
option 54, whose only defect is `yiaddr = 0.0.0.0`, fails specifically at
`LeaseFrom`'s `usableAddress` check and cannot trigger `DHCPDECLINE`. -/
theorem m2_neg :
    zeroAck.durationOpt 51 = some (.seconds 3600) ∧
    ∀ s' srv d, ¬ ClientStep s3 (.recv zeroAck true 300) s' [(.decline zeroAck.yiaddr srv, d)] := by
  refine ⟨by decide +kernel, fun s' srv d h => ?_⟩
  cases h with
  | ackDecline _ _ _ _ _ _ _ hl _ =>
    obtain ⟨l, hl⟩ := hl
    have husable : usableAddress zeroAck.yiaddr (zeroAck.addrOpt 1) = true := hl.1.2.2.1
    exact absurd husable (by decide +kernel)

/-! ## M3: `ClientSessionMust` allows `DHCPINFORM` to drop lease options, forbids adding Option 61 mid-session -/

private def addedCidReq : Message :=
  { request with opts := collect [(53, [3]), (50, [192, 0, 2, 10]), (54, [192, 0, 2, 1]), (61, [1, 2, 3])] }

/-- M3 positive: `DHCPDISCOVER` with `[1, 51]` followed by `DHCPINFORM` with `[1]` satisfies `ClientSessionMust`. -/
theorem m3_pos :
    ClientSessionMust
      [{ discoverMessage with opts := collect [(53, [1]), (55, [1, 51])] },
       { discoverMessage with opts := collect [(53, [8]), (55, [1])] }] := by
  intro i j hij hi hj
  have hi0 : i = 0 := by simp at hi hj; omega
  have hj1 : j = 1 := by simp at hi hj; omega
  subst hi0; subst hj1
  refine ⟨by decide +revert, fun _ _ _ h => ?_⟩
  rcases h with h | h <;> exact absurd h (by decide +revert)

/-- M3 negative: adding Option 61 mid-session (`none` in DISCOVER, `some` in REQUEST) fails `ClientSessionMust`. -/
theorem m3_neg : ¬ ClientSessionMust [discoverMessage, addedCidReq] := by
  intro h
  have h61 := (h 0 1 (by decide) (by decide) (by decide)).1
  exact absurd h61 (by decide)

/-! ## M4: RFC 4361 Type-255 (`IAID + DUID`) client identifiers in `ClientIdTypeShould` -/

private def rfc4361Cid : Bytes := [255, 0, 0, 0, 1, 0, 3, 0, 1, 2, 0, 0, 0, 0, 1]

/-- M4 positive: RFC 4361 Type-255 IAID+DUID client identifier passes `ClientIdTypeShould`. -/
theorem m4_pos : ClientIdTypeShould (fun t => t == 1) false rfc4361Cid := by
  unfold ClientIdTypeShould rfc4361Cid
  left
  exact ⟨rfl, by decide⟩

/-- M4 negative: truncated Type-255 client identifier (`len < 8`) fails `ClientIdTypeShould`. -/
theorem m4_neg : ¬ ClientIdTypeShould (fun t => t == 1) false [255, 0, 0, 1] := by
  unfold ClientIdTypeShould
  rintro (⟨_, hlen⟩ | h0)
  · exact absurd hlen (by decide)
  · exact absurd h0 (by decide)

/-! ## M5: `normalizePrl` prevents `ServerOrderMust` vacuity when Option 3 precedes Option 1 -/

/-- M5 positive: `normalizePrl [3, 1, 6, 15, 42]` produces `[1, 3, 6, 15, 42]`, keeping `[6, 15, 42]` ordered. -/
theorem m5_pos : normalizePrl [3, 1, 6, 15, 42] = [1, 3, 6, 15, 42] := by
  decide

/-- M5 negative: scrambling `[42, 15, 6]` after `[1]` does NOT match `normalizePrl [3, 1, 6, 15, 42]`. -/
theorem m5_neg :
    let prl := normalizePrl [3, 1, 6, 15, 42]
    let sent : List UInt8 := [1, 42, 15, 6, 3]
    sent ≠ (prl.filter (fun c => sent.contains c)).eraseDups := by
  decide

/-! ## M6: `retransmitDiscover` with a new `xid` updates `sentAt` to `now` -/

private def freshDiscover : Message := { discoverMessage with xid := 0x99999999 }

/-- M6 positive: retransmitting `DHCPDISCOVER` with a fresh `xid` at `t = 360000` moves `sentAt` to `360000`. -/
theorem m6_pos :
    ∃ s', ClientStep s1 (.retransmit 360000) s' [(.discover limitedBroadcast, freshDiscover)] ∧
      s'.sentAt = 360000 := by
  refine ⟨_, ClientStep.retransmitDiscover s1 360000 limitedBroadcast freshDiscover rfl (Or.inl rfl), ?_⟩
  decide

/-- M6 negative: keeping stale `sentAt = 0` after changing `xid` at `t = 360000` fails `ClientStep`. -/
theorem m6_neg :
    ∀ s', ClientStep s1 (.retransmit 360000) s' [(.discover limitedBroadcast, freshDiscover)] →
      s'.sentAt ≠ 0 := by
  intro s' h
  cases h with
  | retransmitDiscover => decide

/-! ## M7: Unicast `linkBroadcast = false`, non-zero `known`, and infinite lease default T1/T2 = `none` -/

private def infAck : Message :=
  { ack with opts := collect [(53, [5]), (54, [192, 0, 2, 1]), (51, [255, 255, 255, 255])] }

/-- M7 positive: unicast RENEWING with `linkBroadcast = false` and infinite lease with `t1 = t2 = none` pass. -/
theorem m7_pos :
    ClientDestOk (.requestRenewing 0xC000020A 0xC0000201) none renewDest ∧
    LeaseFrom 0 infAck { addr := 0xC000020A, server := 0xC0000201, t1 := none, t2 := none, expiry := none } := by
  have h51 : infAck.durationOpt 51 = some .infinity := by decide +kernel
  have h58 : infAck.durationOpt 58 = none := by decide +kernel
  have h59 : infAck.durationOpt 59 = none := by decide +kernel
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, by decide +kernel, by decide +kernel, ?_,
    leaseTimers_of_ordered h51 h58 h59 (fun _ => ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩),
    by decide +kernel⟩⟩
  rw [h51]

/-- M7 negative: Ethernet-broadcast RENEWING, `known = some 0`, and infinite lease with finite `t1 = some 0` fail. -/
theorem m7_neg :
    ¬ ClientDestOk (.requestRenewing 0xC000020A 0xC0000201) none { renewDest with linkBroadcast := true } ∧
    ¬ ClientDestOk (.discover 0) (some 0) ⟨some 0, 0, serverPort, false, none, 20⟩ ∧
    ¬ LeaseFrom 0 infAck { addr := 0xC000020A, server := 0xC0000201, t1 := some 0, t2 := some 1, expiry := none } := by
  refine ⟨fun h => absurd h.2.2.1 (by decide), fun h => ?_, fun h => ?_⟩
  · rcases h.2.2.1 with ⟨h0, _⟩ | ⟨a, ha, hhost, _⟩
    · exact absurd h0 (by decide)
    · cases ha; exact absurd hhost (by decide)
  · obtain ⟨d, hd, -, hinf, -⟩ := h.2.2.2.2.1
    rw [show infAck.durationOpt 51 = some .infinity by decide +kernel] at hd
    cases hd
    have ht1 := (hinf rfl).1 (by decide +kernel)
    cases ht1

/-! ## Minor checks (`m1`, `m2`, `m5`) -/

/-- m1 positive & negative: contiguous subnet masks pass, `0.0.0.0`/non-contiguous fail; all-NUL text/hostname fail. -/
theorem m1_minor_witness :
    (Kind.subnetMask.decode [255, 255, 255, 0]).isSome = true ∧
    (Kind.subnetMask.decode [0, 0, 0, 0]).isNone = true ∧
    (Kind.subnetMask.decode [0, 0, 0, 255]).isNone = true ∧
    ((Kind.text true).decode [0]).isNone = true ∧
    ((Kind.text true).decode [97, 0, 98]).isNone = true ∧
    (Kind.hostName.decode [0]).isNone = true ∧
    (Kind.hostName.decode [97, 0]).isSome = true := by
  decide

/-- m5 witness: collecting an offer in SELECTING keeps `clientRetryContext = some (0, 0, 0)` (not `none`). -/
theorem m5_minor_witness : clientRetryContext (run.take 2) = some (0, 0, 0) := ctx2

/-! ## D3: Unrequested configuration parameters with `want c = none` are forbidden (`ServerParamsMust`) -/

private def badRouterOffer : Message :=
  { offer with opts := collect [(53, [2]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16]),
    (3, [192, 0, 2, 1])] }

/-- D3 positive: with no configured parameters (`want = fun _ => none`), a DHCPOFFER
carrying no configuration parameters satisfies `ServerParamsMust`. -/
theorem d3_pos :
    cfg.SelectOk none (netOf discoverMessage iface) discoverMessage (fun _ => none) ∧
    ServerParamsMust self (fun _ => none) (.offer discoverMessage) offer :=
  ⟨select_none none rfl discoverMessage discover_opts.1 discover_opts.2.1,
   params_none (.offer discoverMessage) offer (fun h => by cases h) discover_opts.1 offer_no_config⟩

/-- D3 negative (converted from `dhcp-params.lean`): with `want = fun _ => none`, a
DHCPOFFER inventing an unrequested, unconfigured router (option 3) fails `ServerParamsMust`. -/
theorem d3_neg :
    ¬ ServerParamsMust self (fun _ => none) (.offer discoverMessage) badRouterOffer := by
  intro h
  have h3 := h.1 3 (by decide) rfl (Or.inl ⟨by decide, by decide⟩)
  exact absurd h3 (by decide +kernel)

/-! ## D4: Chained server runs (`ServerRunOk`) and active-binding preservation on `ServerTickStep` -/

private def db1Expired : ServerDb :=
  { db1 with binding := fun k =>
      if k = cfg.key request iface then some { binding with released := true } else none }

private def d4ValidRun : List ServerRunStep :=
  [ { now := 0, db := db0,
      ev := .recv iface discoverMessage (some (.offer discoverMessage, offer, offerBytes, replyDest)),
      db' := db0 },
    { now := 0, db := db0,
      ev := .recv iface request (some (.ackRequest request, ack, ackBytes, replyDest)),
      db' := db1 },
    { now := 1800, db := db1, ev := .tick, db' := db1 },
    { now := 3600, db := db1, ev := .tick, db' := db1Expired } ]

/-- D4 positive: a chained OFFER → ACK → mid-lease tick (preserving active binding) →
expiry tick (marking expired binding released) satisfies `ServerRunOk`. -/
theorem d4_pos : ServerRunOk self cfg d4ValidRun := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < 3 := by simp [d4ValidRun] at hi; omega
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · omega
  · intro i hi
    have hi' : i < 3 := by simp [d4ValidRun] at hi; omega
    rcases i with _ | _ | _ | i
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · change 1800 ≤ 3600; omega
    · omega
  · intro r hr
    simp only [d4ValidRun, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact server_offers
    · exact server_acks
    · exact ⟨fun k b hb => by
          unfold ServerDb.active at hb
          cases hbk : db1.binding k with
          | none => rw [hbk] at hb; cases hb
          | some b0 => rw [hbk] at hb; split at hb <;> simp_all,
        fun _ _ => Or.inl rfl, fun _ h => h, fun _ h hn => absurd h hn,
        fun _ _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl⟩
    · refine ⟨?_, ?_, fun _ h => h, fun _ h hn => absurd h hn,
        fun _ _ => rfl, fun _ _ => rfl, fun _ => Or.inl rfl⟩
      · intro k b hb
        unfold ServerDb.active db1 at hb
        by_cases hk : k = cfg.key request iface
        · subst hk; simp [binding, ltT] at hb
        · simp [hk] at hb
      · intro k _
        by_cases hk : k = cfg.key request iface
        · subst hk; right; right; exact ⟨binding, by simp [db1], by simp [db1Expired]⟩
        · left; simp [db1Expired, db1, db0, hk]

/-- D4 negative: (1) a tick at t = 1800 that drops an active binding fails `ServerRunOk`,
and (2) a run that fails to chain `db'` to the next step's `db` fails `ServerRunOk`. -/
theorem d4_neg :
    ¬ ServerRunOk self cfg
      [ { now := 0, db := db0,
          ev := .recv iface request (some (.ackRequest request, ack, ackBytes, replyDest)),
          db' := db1 },
        { now := 1800, db := db1, ev := .tick, db' := db0 } ] ∧
    ¬ ServerRunOk self cfg
      [ { now := 0, db := db0,
          ev := .recv iface request (some (.ackRequest request, ack, ackBytes, replyDest)),
          db' := db1 },
        { now := 1800, db := db0, ev := .tick, db' := db0 } ] := by
  constructor
  · intro h
    have htick : ServerTickStep cfg 1800 db1 db0 :=
      h.2.2 { now := 1800, db := db1, ev := .tick, db' := db0 } (by simp)
    have hact : db1.active 1800 (cfg.key request iface) = some binding := by
      simp [ServerDb.active, db1, binding, ltT]
    have hkeep := htick.1 (cfg.key request iface) binding hact
    simp [db0] at hkeep
  · intro h
    have hchain : db1 = db0 := h.1 0 (by decide)
    have hbind := congrArg (fun d => d.binding (cfg.key request iface)) hchain
    simp [db1, db0] at hbind

/-! ## D5: Decline probation clearing on `ServerTickStep` (converted from `dhcp-unavail.lean`) -/

private def probCfg : ServerConfig := { cfg with declineProbation := some 600 }

private def dbDeclined100 : ServerDb :=
  { db0 with
    unavailable := fun a => a = 0xC000020A
    declinedAt := fun a => if a = 0xC000020A then some 100 else none }

private theorem decline_step_100 (c : ServerConfig) :
    ServerStepOk self c 100 iface (offeredTo (c.key exDecline iface)) exDecline none
      dbDeclined100 := by
  refine ⟨?_, fun _ hx => by cases hx⟩
  unfold ServerStep
  rw [show exDecline.op = .bootRequest from rfl,
      show exDecline.msgType = some .decline by decide +kernel]
  refine ⟨rfl, ?_⟩
  rw [show exDecline.serverId = some 0xC0000201 by decide +kernel]
  have hrip : exDecline.requestedIp = some 0xC000020A := by decide +kernel
  refine ⟨fun _ => ⟨fun _ => ?_, fun hn =>
    absurd ⟨0xC000020A, hrip, Or.inr (by simp [offeredTo])⟩ hn⟩, fun h => absurd rfl h⟩
  refine ⟨fun a => ?_, fun a => ?_, by simp [offeredTo, dbDeclined100, db0], fun _ _ => rfl⟩
  · simp [dbDeclined100, offeredTo, db0, hrip, eq_comm]
  · simp [dbDeclined100, offeredTo, db0, hrip, eq_comm]

/-- D5 positive: with a 600 s probation period, a DHCPDECLINE at t = 100 marks
`192.0.2.10` unavailable, and a tick at t = 700 (`100 + 600 ≤ 700`) legally clears
the decline mark in `ServerRunOk`. -/
theorem d5_pos :
    ServerRunOk self probCfg
      [ { now := 100, db := offeredTo (probCfg.key exDecline iface), ev := .recv iface exDecline none, db' := dbDeclined100 },
        { now := 700, db := dbDeclined100, ev := .tick, db' := db0 } ] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 := by simp at hi; omega
    subst this; rfl
  · intro i hi
    have : i = 0 := by simp at hi; omega
    subst this; change 100 ≤ 700; omega
  · intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · exact decline_step_100 probCfg
    · refine ⟨fun k b hb => by simp [ServerDb.active, dbDeclined100, db0] at hb,
        fun _ _ => Or.inl rfl, fun _ h => False.elim h, ?_, fun _ h => False.elim h,
        fun _ _ => rfl, fun _ => Or.inl rfl⟩
      intro a ha _
      simp only [dbDeclined100] at ha
      subst ha
      exact ⟨600, 100, rfl, by simp [dbDeclined100], by decide⟩

/-- D5 negative: (1) clearing the decline mark early at t = 699 (`100 + 600 > 699`)
fails `ServerRunOk` under `probCfg`, and (2) clearing it at t = 10000 fails `ServerRunOk`
when `declineProbation = none`. -/
theorem d5_neg :
    ¬ ServerRunOk self probCfg
      [ { now := 100, db := offeredTo (probCfg.key exDecline iface), ev := .recv iface exDecline none, db' := dbDeclined100 },
        { now := 699, db := dbDeclined100, ev := .tick, db' := db0 } ] ∧
    ¬ ServerRunOk self cfg
      [ { now := 100, db := offeredTo (cfg.key exDecline iface), ev := .recv iface exDecline none, db' := dbDeclined100 },
        { now := 10000, db := dbDeclined100, ev := .tick, db' := db0 } ] := by
  constructor
  · intro h
    have htick : ServerTickStep probCfg 699 dbDeclined100 db0 :=
      h.2.2 { now := 699, db := dbDeclined100, ev := .tick, db' := db0 } (by simp)
    obtain ⟨d, t0, hd, ht0, hle⟩ :=
      htick.2.2.2.1 0xC000020A (by simp [dbDeclined100]) (by simp [db0])
    simp only [probCfg, Option.some.injEq] at hd
    simp only [dbDeclined100, ↓reduceIte, Option.some.injEq] at ht0
    omega
  · intro h
    have htick : ServerTickStep cfg 10000 dbDeclined100 db0 :=
      h.2.2 { now := 10000, db := dbDeclined100, ev := .tick, db' := db0 } (by simp)
    obtain ⟨d, t0, hd, _, _⟩ :=
      htick.2.2.2.1 0xC000020A (by simp [dbDeclined100]) (by simp [db0])
    simp [cfg] at hd

#print axioms d3_pos
#print axioms d3_neg
#print axioms d4_pos
#print axioms d4_neg
#print axioms d5_pos
#print axioms d5_neg

#print axioms c1_pos
#print axioms c1_neg
#print axioms c2_pos
#print axioms c2_neg
#print axioms c3_pos
#print axioms c3_neg
#print axioms c4_pos
#print axioms c4_neg
#print axioms c5_pos
#print axioms c5_neg
#print axioms c6_pos
#print axioms c6_neg
#print axioms c7_pos
#print axioms c7_neg
#print axioms c8_pos
#print axioms c8_neg
#print axioms m1_pos
#print axioms m1_neg
#print axioms m2_pos
#print axioms m2_neg
#print axioms m3_pos
#print axioms m3_neg
#print axioms m4_pos
#print axioms m4_neg
#print axioms m5_pos
#print axioms m5_neg
#print axioms m6_pos
#print axioms m6_neg
#print axioms m7_pos
#print axioms m7_neg
#print axioms m1_minor_witness
#print axioms m5_minor_witness

/-! ## `TimersReturned` and `ServerSendShould`: RFC 2131 §4.4.5 "The server
SHOULD return T1 and T2", under the MUSTs

The rule as first written (both timers in every DHCPOFFER and DHCPACK to a
DHCPREQUEST) contradicted the MUSTs on valid replies: a 1-second lease has
no T2 that meets `ServerTimesMust`, and a requested timer no rule selects
"MUST NOT" be returned (`ServerParamsMust`). `TimersReturned` asks for every
unrequested timer that a reply meeting every MUST can carry. -/

private instance shouldDec (r : Req) (p : Bool) : Decidable (r.shouldHold p) := by
  cases r <;> simp only [Req.shouldHold, Req.mustHold] <;> infer_instance

/-- An offer of 192.0.2.10 for `lease` (option 51 octets) with the message
option and the timer options `t`. -/
private def timedOffer (lease : Bytes) (t : List (UInt8 × Bytes)) : Message :=
  { offer with opts := collect ([(53, [2]), (54, [192, 0, 2, 1]), (51, lease), (56, [79, 75])] ++ t) }

/-- Options after those a code does not name leave its value alone. -/
private theorem collect_append_ne (l t : List (UInt8 × Bytes)) (c : UInt8)
    (h : ∀ p ∈ t, p.1 ≠ c) : collect (l ++ t) c = collect l c := by
  unfold collect
  rw [List.filter_append]
  have : t.filter (fun p => p.1 == c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp [h p hp]
  rw [this, List.append_nil]

/-- Two timed offers differ only in their timers. -/
private theorem timed_other (lease : Bytes) (t t' : List (UInt8 × Bytes))
    (ht : ∀ p ∈ t, p.1 = 58 ∨ p.1 = 59) (ht' : ∀ p ∈ t', p.1 = 58 ∨ p.1 = 59) (c : UInt8)
    (h58 : c ≠ 58) (h59 : c ≠ 59) : (timedOffer lease t').opts c = (timedOffer lease t).opts c := by
  have hn : ∀ (u : List (UInt8 × Bytes)), (∀ p ∈ u, p.1 = 58 ∨ p.1 = 59) → ∀ p ∈ u, p.1 ≠ c := by
    intro u hu p hp he
    rcases hu p hp with h | h <;> rw [he] at h
    · exact h58 h
    · exact h59 h
  show collect (_ ++ t') c = collect (_ ++ t) c
  rw [collect_append_ne _ _ _ (hn t' ht'), collect_append_ne _ _ _ (hn t ht)]

private theorem discover_requests (c : UInt8) : discoverMessage.requests c = false := by
  simp [Message.requests, Message.prl, discover_opts.1]

/-- `ServerParamsMust` with nothing selected, for a reply that carries no
configuration parameter but the timers (which, unrequested, only
`ServerTimesMust` and `TimersReturned` govern). -/
private theorem params_timers (m : Message)
    (hno : ∀ c, isConfigParam c = true → c ≠ 58 → c ≠ 59 → m.has c = false) :
    ServerParamsMust self (fun _ => none) (.offer discoverMessage) m := by
  refine ⟨fun c hc _ hr => ?_, fun c v _ h => (by cases h), ?_⟩
  · rcases hr with ⟨h58, h59⟩ | hr
    · exact hno c hc h58 h59
    · rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
        discover_requests] at hr
      cases hr
  · intro m' _ _ _ _ _ _ _ _ _
    simp [carried]

/-- A timed offer carries no configuration parameter but the timers. -/
private theorem timed_no_config (lease : Bytes) (t : List (UInt8 × Bytes))
    (ht : ∀ p ∈ t, p.1 = 58 ∨ p.1 = 59) :
    ∀ c, isConfigParam c = true → c ≠ 58 → c ≠ 59 → (timedOffer lease t).has c = false := by
  intro c hc h58 h59
  have h51 : c ≠ 51 := by rintro rfl; revert hc; decide
  have h53 : c ≠ 53 := by rintro rfl; revert hc; decide
  have h54 : c ≠ 54 := by rintro rfl; revert hc; decide
  have h56 : c ≠ 56 := by rintro rfl; revert hc; decide
  have hn : ∀ p ∈ t, p.1 ≠ c := by
    intro p hp he
    rcases ht p hp with h | h <;> rw [he] at h
    · exact h58 h
    · exact h59 h
  unfold Message.has
  show (collect (_ ++ t) c).isSome = false
  rw [collect_append_ne _ _ _ hn]
  simp [collect, List.filter, beq_false_of_ne h51.symm, beq_false_of_ne h53.symm,
    beq_false_of_ne h54.symm, beq_false_of_ne h56.symm]

/-! ### The replies the negative witnesses name, with every MUST -/

/-- A 1-second offer with T1 of 0 seconds. -/
private def shortT1 : Message := timedOffer [0, 0, 0, 1] [(58, [0, 0, 0, 0])]

private def shortT1Bytes : Bytes :=
  replyHeader ++ List.replicate 192 0 ++ cookie ++
    [53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 0, 1, 56, 2, 79, 75, 58, 4, 0, 0, 0, 0, 255]

private theorem shortT1_conforms : Conforms shortT1Bytes shortT1 :=
  conforms_of_check (by decide +kernel)

/-- A 2-second offer with T1 of 0 seconds and T2 of 1 second. -/
private def twoTimers : Message := timedOffer [0, 0, 0, 2] [(58, [0, 0, 0, 0]), (59, [0, 0, 0, 1])]

private def twoTimersBytes : Bytes :=
  replyHeader ++ List.replicate 192 0 ++ cookie ++
    [53, 1, 2, 54, 4, 192, 0, 2, 1, 51, 4, 0, 0, 0, 2, 56, 2, 79, 75, 58, 4, 0, 0, 0, 0,
      59, 4, 0, 0, 0, 1, 255]

private theorem twoTimers_conforms : Conforms twoTimersBytes twoTimers :=
  conforms_of_check (by decide +kernel)

/-- The Table 3, §4.1 and §4.3 MUSTs of a timed offer. -/
private theorem timed_send_must (lease : Bytes) (t : List (UInt8 × Bytes))
    (hrule : ∀ c, (serverOptionRule (.offer discoverMessage) c).mustHold
      ((timedOffer lease t).has c))
    (hsid : (timedOffer lease t).serverId = some 0xC0000201)
    (htype : (timedOffer lease t).msgType = some (ServerSend.offer discoverMessage).type)
    (hlease : ((timedOffer lease t).durationOpt 51).isSome = true) :
    ServerSendMust self (.offer discoverMessage) (timedOffer lease t) := by
  refine ⟨by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, Or.inl rfl, rfl, rfl, rfl,
    htype, hrule, ?_, ⟨0xC0000201, hsid, rfl⟩, hlease⟩
  intro id h
  change discoverMessage.opts 61 = some id at h
  rw [discover_opts.2.2.1] at h
  cases h

private theorem shortT1_musts :
    ServerSendMust self (.offer discoverMessage) shortT1 ∧ ServerTimesMust shortT1 ∧
      ServerParamsMust self (fun _ => none) (.offer discoverMessage) shortT1 ∧
      ServerBytesMust (.offer discoverMessage) shortT1Bytes ∧
      ServerOrderMust (.offer discoverMessage) shortT1 shortT1Bytes ∧
      ServerAddressMust (.offer discoverMessage) shortT1 := by
  refine ⟨timed_send_must _ _ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_,
    params_timers _ (timed_no_config _ _ (by simp)), ⟨fun rd hd h1 _ => ?_, ?_⟩, ?_, ?_⟩
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · have h51 : shortT1.durationOpt 51 = some (.seconds 1) := by decide +kernel
    have h58 : shortT1.durationOpt 58 = some (.seconds 0) := by decide +kernel
    have h59 : shortT1.durationOpt 59 = none := by decide +kernel
    unfold ServerTimesMust
    simp only [h51, h58, h59, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none]
    left
    decide
  · obtain ⟨rd', hd', hm, _⟩ := shortT1_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · have hl : shortT1Bytes.length = 266 := by decide +kernel
    simp only [ServerSend.req, discover_opts.2.2.2, hl, ipUdpHeaders]
    decide
  · intro l hl
    change discoverMessage.opts 55 = some l at hl
    rw [discover_opts.1] at hl
    cases hl
  · simp only [ServerAddressMust]
    decide +kernel

private theorem twoTimers_musts :
    ServerSendMust self (.offer discoverMessage) twoTimers ∧ ServerTimesMust twoTimers ∧
      ServerParamsMust self (fun _ => none) (.offer discoverMessage) twoTimers ∧
      ServerBytesMust (.offer discoverMessage) twoTimersBytes ∧
      ServerOrderMust (.offer discoverMessage) twoTimers twoTimersBytes ∧
      ServerAddressMust (.offer discoverMessage) twoTimers := by
  refine ⟨timed_send_must _ _ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel), ?_,
    params_timers _ (timed_no_config _ _ (by simp)), ⟨fun rd hd h1 _ => ?_, ?_⟩, ?_, ?_⟩
  · intro c
    unfold serverOptionRule Req.mustHold
    split <;> decide +revert +kernel
  · have h51 : twoTimers.durationOpt 51 = some (.seconds 2) := by decide +kernel
    have h58 : twoTimers.durationOpt 58 = some (.seconds 0) := by decide +kernel
    have h59 : twoTimers.durationOpt 59 = some (.seconds 1) := by decide +kernel
    unfold ServerTimesMust
    simp only [h51, h58, h59, Option.map_some, Option.getD_some]
    left
    decide
  · obtain ⟨rd', hd', hm, _⟩ := twoTimers_conforms
    rw [hd] at hd'
    cases hd'
    rw [hm] at h1
    exact absurd h1 (by decide +kernel)
  · have hl : twoTimersBytes.length = 272 := by decide +kernel
    simp only [ServerSend.req, discover_opts.2.2.2, hl, ipUdpHeaders]
    decide
  · intro l hl
    change discoverMessage.opts 55 = some l at hl
    rw [discover_opts.1] at hl
    cases hl
  · simp only [ServerAddressMust]
    decide +kernel

/-- The lease of a reply `m'` that keeps the lease time option of `m`
(Table 3: MUST in a DHCPOFFER, so `TimersReturned` keeps it). -/
private theorem lease_kept (m m' : Message)
    (hother : ∀ c, c ≠ 58 → c ≠ 59 →
      m'.opts c = m.opts c ∨
        (m'.opts c = none ∧ serverOptionRule (.offer discoverMessage) c = .may ∧
          (isConfigParam c = true → (fun _ => (none : Option Bytes)) c = none))) :
    m'.durationOpt 51 = m.durationOpt 51 := by
  rcases hother 51 (by decide) (by decide) with h | ⟨_, hr, _⟩
  · simp only [Message.durationOpt, Message.value, h]
  · exact absurd hr (by decide)

/-- Positive witness: a 1-second lease with T1 of 0 seconds and no T2
returns every timer the MUSTs leave room for, since no T2 comes after any T1
and before the lease ends. -/
theorem timers_returned_short :
    TimersReturned self (fun _ => none) (.offer discoverMessage) shortT1 := by
  intro m' _ _ _ _ _ hother hdur _ _ htimes _ _ _ _ hsup c hc _ hhas
  rcases hc with rfl | rfl
  · decide +kernel
  · exfalso
    have hr : discoverMessage.requests 58 = false := discover_requests 58
    have h58 := hsup 58 (Or.inl rfl) hr (by decide +kernel)
    obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp (hdur 58 (Or.inl rfl) hr h58)
    obtain ⟨d2, hd2⟩ :=
      Option.isSome_iff_exists.mp (hdur 59 (Or.inr rfl) (discover_requests 59) hhas)
    have hl : m'.durationOpt 51 = some (.seconds 1) := by
      rw [lease_kept shortT1 m' hother]; decide +kernel
    simp only [ServerTimesMust, hl, hd1, hd2, Option.map_some, Option.getD_some] at htimes
    rcases htimes with ⟨h1, h2⟩ | ⟨h, _⟩
    · cases d1 <;> cases d2 <;> simp [durBefore, Duration.scale] at h1 h2
      omega
    · cases h

/-- Negative witness: a 1-second lease with no timers leaves out a T1 that
fits (0 seconds, before the default T2 of 0.875 seconds) in a reply that
meets every MUST (`shortT1`). -/
theorem timers_returned_missing_t1 :
    ¬ TimersReturned self (fun _ => none) (.offer discoverMessage) (timedOffer [0, 0, 0, 1] []) := by
  intro h
  obtain ⟨hs, ht, hp, hb, ho, ha⟩ := shortT1_musts
  have := h shortT1 shortT1Bytes rfl (Or.inl rfl) (Or.inl rfl)
    (fun c _ hr => by rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
      discover_requests] at hr; cases hr)
    (fun c h58 h59 => Or.inl (timed_other _ _ _ (by simp) (by simp) c h58 h59))
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    shortT1_conforms hs ht hp hb ho ha
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    58 (Or.inl rfl) (discover_requests 58) (by decide +kernel)
  revert this
  decide +kernel

/-- Negative witness: a 2-second lease with T1 of 1 second alone, when T1 of
0 and T2 of 1 second fit together in a reply that meets every MUST
(`twoTimers`), does not return as many timers as it can. -/
theorem timers_returned_blocks_t2 :
    ¬ TimersReturned self (fun _ => none) (.offer discoverMessage)
      (timedOffer [0, 0, 0, 2] [(58, [0, 0, 0, 1])]) := by
  intro h
  obtain ⟨hs, ht, hp, hb, ho, ha⟩ := twoTimers_musts
  have := h twoTimers twoTimersBytes rfl (Or.inl rfl) (Or.inl rfl)
    (fun c _ hr => by rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
      discover_requests] at hr; cases hr)
    (fun c h58 h59 => Or.inl (timed_other _ _ _ (by simp) (by simp) c h58 h59))
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    twoTimers_conforms hs ht hp hb ho ha
    (fun c hc _ hm => by rcases hc with rfl | rfl <;> revert hm <;> decide +kernel)
    59 (Or.inr rfl) (discover_requests 59) (by decide +kernel)
  revert this
  decide +kernel

private theorem uint8_of_toNat (c : UInt8) : c = UInt8.ofNat c.toNat :=
  UInt8.ofNat_toNat.symm

private theorem range12 (k : Nat) (h1 : 50 ≤ k) (h2 : k ≤ 61) :
    k = 50 ∨ k = 51 ∨ k = 52 ∨ k = 53 ∨ k = 54 ∨ k = 55 ∨ k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨
      k = 60 ∨ k = 61 := by
  omega

/-- The Table 3 rules: each code for which `serverOptionRule` asks something
of a DHCPOFFER or DHCPACK to a DHCPREQUEST (50 to 61) is decided on the
message, and every other code is MAY there. -/
private theorem rules_should (s : ServerSend) (hs : s = .offer s.req ∨ s = .ackRequest s.req)
    (m : Message)
    (h : ∀ k, 50 ≤ k → k ≤ 61 →
      (serverOptionRule s (UInt8.ofNat k)).shouldHold (m.has (UInt8.ofNat k))) :
    ∀ c, (serverOptionRule s c).shouldHold (m.has c) := by
  intro c
  by_cases hc : 50 ≤ c.toNat ∧ c.toNat ≤ 61
  · rw [uint8_of_toNat c]
    exact h _ hc.1 hc.2
  · have hr : serverOptionRule s c = .may := by
      unfold serverOptionRule
      dsimp only
      split
      all_goals first
        | omega
        | (rcases hs with hs | hs <;> rw [hs] <;> rfl)
    rw [hr]
    trivial

/-- The DHCPOFFER of `DhcpRun` with the message option and T1 and T2 at the
§4.4.5 defaults of its one-hour lease. -/
private def fullOffer : Message :=
  timedOffer [0, 0, 14, 16] [(58, [0, 0, 7, 8]), (59, [0, 0, 12, 78])]

/-- Positive witness: that offer meets every reply SHOULD. -/
theorem send_should_offer :
    ServerSendShould self (fun _ => none) (.offer discoverMessage) none fullOffer := by
  refine ⟨rules_should _ (Or.inl rfl) _ ?_, trivial, trivial, ?_⟩
  · intro k h1 h2
    rcases range12 k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> decide +kernel
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c hc _ _
    rcases hc with rfl | rfl <;> decide +kernel

/-- Negative witness: an offer without the 'message' option fails the Table 3
SHOULD. -/
theorem send_should_no_message :
    ¬ ServerSendShould self (fun _ => none) (.offer discoverMessage) none
      { fullOffer with opts := fun c => if c = 56 then none else fullOffer.opts c } := by
  intro h
  have := h.1 56
  revert this
  decide +kernel

/-! ## `ServerRunSendShould`: the DHCPACK against the DHCPOFFER it answers
(RFC 2131 §3.1 step 4) -/

/-- The DHCPACK of `DhcpRun` with the message option and the timers `t`. -/
private def timedAck (t : List (UInt8 × Bytes)) : Message :=
  { ack with opts := collect ([(53, [5]), (54, [192, 0, 2, 1]), (51, [0, 0, 14, 16]),
    (56, [79, 75])] ++ t) }

/-- A run of the server of `DhcpServerRun`: the DHCPOFFER `fullOffer` to the
DHCPDISCOVER, then the DHCPACK `a` to the DHCPREQUEST that answers it. -/
private def dora2 (a : Message) : List ServerRunStep :=
  [⟨0, db0, .recv iface discoverMessage (some (.offer discoverMessage, fullOffer, [], replyDest)), db0⟩,
   ⟨0, db0, .recv iface request (some (.ackRequest request, a, [], replyDest)), db1⟩]

/-- With no parameter requested and none configured, the §4.3.1 selection
selects nothing. -/
private theorem want_none (b : Option Binding) (hb : b = none) (req : Message)
    (hprl : req.opts 55 = none) (h60 : req.opts 60 = none) (want : UInt8 → Option Bytes)
    (h : cfg.SelectOk b (netOf req iface) req want) : want = fun _ => none := by
  funext c
  have hc := h c
  subst hb
  have hr : req.requests c = false := by simp [Message.requests, Message.prl, hprl]
  simp [ServerConfig.choices, hr, ServerConfig.later, cfg, h60] at hc
  exact hc

private theorem dora2_offerTo (a : Message) :
    offerTo cfg ((dora2 a).take 1) (cfg.key request iface) request.xid = some fullOffer := by
  have hk : cfg.key discoverMessage iface = cfg.key request iface := by decide +kernel
  have hx : fullOffer.xid = request.xid := by decide +kernel
  simp [dora2, offerTo, hk, hx]

/-- The DHCPACK with T1 and T2 as the offer gave them. -/
private def goodAck : Message := timedAck [(58, [0, 0, 7, 8]), (59, [0, 0, 12, 78])]

/-- The ACK step of `dora2 a`, as `ServerRunSendShould` reads it. -/
private def ackShould (a : Message) : Prop :=
  ∀ want, cfg.SelectOk (db0.binding (cfg.key request iface)) (netOf request iface) request want →
    ServerSendShould self want (.ackRequest request)
      (if request.has 54 = true then offerTo cfg ((dora2 a).take 1) (cfg.key request iface)
        request.xid else none) a

/-- Positive witness: a DHCPACK whose parameters are the offer's meets
`ServerRunSendShould` on the run. -/
theorem run_send_should_pos : ServerRunSendShould self cfg (dora2 goodAck) := by
  intro i hi
  match i, hi with
  | 0, _ =>
    intro want hw
    rw [want_none _ rfl _ discover_opts.1 discover_opts.2.1 want hw]
    exact send_should_offer
  | 1, _ =>
    show ackShould goodAck
    intro want hw
    rw [want_none _ rfl _ request_opts.1 request_opts.2.1 want hw]
    have h54 : request.has 54 = true := by decide +kernel
    rw [if_pos_eq h54, dora2_offerTo]
    refine ⟨rules_should _ (Or.inr rfl) _ ?_, trivial, ?_, ?_⟩
    · intro k h1 h2
      rcases range12 k h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> decide +kernel
    · intro c hcp ho hm
      by_cases h58 : c = 58
      · subst h58; decide +kernel
      by_cases h59 : c = 59
      · subst h59; decide +kernel
      exfalso
      have h51 : c ≠ 51 := by rintro rfl; revert hcp; decide
      have h53 : c ≠ 53 := by rintro rfl; revert hcp; decide
      have h54' : c ≠ 54 := by rintro rfl; revert hcp; decide
      have h56 : c ≠ 56 := by rintro rfl; revert hcp; decide
      have hn : fullOffer.opts c = none := by
        simp [fullOffer, timedOffer, collect, List.filter, beq_false_of_ne h51.symm,
          beq_false_of_ne h53.symm, beq_false_of_ne h54'.symm, beq_false_of_ne h56.symm,
          beq_false_of_ne (Ne.symm h58), beq_false_of_ne (Ne.symm h59)]
      rw [Message.has, hn] at ho; cases ho
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c hc _ _
      rcases hc with rfl | rfl <;> decide +kernel

/-- Negative witness: a DHCPACK with a T1 other than the offer's conflicts
with the DHCPOFFER the client answers. -/
theorem run_send_should_conflict :
    ¬ ServerRunSendShould self cfg (dora2 (timedAck [(58, [0, 0, 3, 232]), (59, [0, 0, 12, 78])])) := by
  intro h
  have h1 : ackShould (timedAck [(58, [0, 0, 3, 232]), (59, [0, 0, 12, 78])]) := h 1 (by decide)
  have h54 : request.has 54 = true := by decide +kernel
  have := (h1 (fun _ => none) (select_none none rfl request request_opts.1 request_opts.2.1)).2.2.1
  rw [if_pos_eq h54, dora2_offerTo] at this
  have h58 := this 58 (by decide) (by decide +kernel) (by decide +kernel)
  revert h58
  decide +kernel

#print axioms timers_returned_short
#print axioms timers_returned_missing_t1
#print axioms timers_returned_blocks_t2
#print axioms send_should_offer
#print axioms send_should_no_message
#print axioms run_send_should_pos
#print axioms run_send_should_conflict

/-! ## `TimersBoth`, `TimersBothPossible` and `ServerRunTimersBoth`: the
§4.4.5 rule as first written, and where it can hold

`timers_returned_both` shows `TimersReturned` asks for both timers wherever a
reply can carry them. The witnesses below show the first wording could not
stay: on a 1-second lease no reply carries both timers and meets every MUST,
and the reply that returns every timer it can (`shortT1`, which meets
`TimersReturned`) fails `TimersBoth`. -/

/-- The offer of a 2-second lease with T1 of 1 second alone: `twoTimers`
carries both timers there. -/
private def blockedT2 : Message := timedOffer [0, 0, 0, 2] [(58, [0, 0, 0, 1])]

/-- Positive witness: the offer with T1 and T2 at the §4.4.5 defaults carries
both timers. -/
theorem timers_both_full : TimersBoth fullOffer := by
  constructor <;> decide +kernel

/-- Negative witness: the 1-second offer with T1 alone does not carry both
timers, though it meets `TimersReturned` (`timers_returned_short`). -/
theorem timers_both_short : ¬ TimersBoth shortT1 := by
  intro h
  have h59 := h.2
  revert h59
  decide +kernel

/-- Positive witness: both timers can be returned for `blockedT2`, by the
reply `twoTimers` (T1 of 0 and T2 of 1 second), which meets every MUST. -/
theorem timers_both_possible_blocked :
    TimersBothPossible self (fun _ => none) (.offer discoverMessage) blockedT2 := by
  obtain ⟨hs, ht, hp, hb, ho, ha⟩ := twoTimers_musts
  refine ⟨twoTimers, twoTimersBytes, rfl, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, twoTimers_conforms,
    hs, ht, hp, hb, ho, ha⟩
  · intro c _ hr
    rw [show (ServerSend.offer discoverMessage).req = discoverMessage from rfl,
      discover_requests] at hr
    cases hr
  · exact fun c h58 h59 => Or.inl (timed_other _ _ _ (by simp) (by simp) c h58 h59)
  · intro c hc
    rcases hc with rfl | rfl <;> decide +kernel

/-- Negative witness: on a 1-second lease both timers cannot be returned. No
reply that keeps `shortT1`'s lease and carries T1 and T2 as durations meets
`ServerTimesMust`: T2 would have to fall after T1 and before one second. -/
theorem timers_both_impossible_short :
    ¬ TimersBothPossible self (fun _ => none) (.offer discoverMessage) shortT1 := by
  intro h
  obtain ⟨m', _, _, _, _, _, hother, hdur, _, _, htimes, _⟩ := h
  obtain ⟨d1, hd1⟩ := Option.isSome_iff_exists.mp (hdur 58 (Or.inl rfl))
  obtain ⟨d2, hd2⟩ := Option.isSome_iff_exists.mp (hdur 59 (Or.inr rfl))
  have hl : m'.durationOpt 51 = some (.seconds 1) := by
    rw [lease_kept shortT1 m' hother]; decide +kernel
  simp only [ServerTimesMust, hl, hd1, hd2, Option.map_some, Option.getD_some] at htimes
  rcases htimes with ⟨h1, h2⟩ | ⟨h, _⟩
  · cases d1 <;> cases d2 <;> simp [durBefore, Duration.scale] at h1 h2
    omega
  · cases h

/-- A run of the server of `DhcpServerRun` that answers the DHCPDISCOVER
with the offer `o`. -/
private def offerRun (o : Message) : List ServerRunStep :=
  [⟨0, db0, .recv iface discoverMessage (some (.offer discoverMessage, o, [], replyDest)), db0⟩]

/-- Positive witness: the run whose offer and acknowledgement carry T1 and T2
at the §4.4.5 defaults returns both timers wherever it can. -/
theorem run_timers_both_pos : ServerRunTimersBoth self cfg (dora2 goodAck) :=
  run_send_should_timers_both run_send_should_pos

/-- Negative witness: a run whose offer of a 2-second lease carries T1 alone,
where `twoTimers` carries both and meets every MUST. -/
theorem run_timers_both_blocked : ¬ ServerRunTimersBoth self cfg (offerRun blockedT2) := by
  intro h
  have h0 := h 0 (by decide)
  have hb : TimersBoth blockedT2 :=
    h0 (fun _ => none) (select_none none rfl discoverMessage discover_opts.1 discover_opts.2.1)
      timers_both_possible_blocked
  have h59 := hb.2
  revert h59
  decide +kernel

#print axioms timers_both_full
#print axioms timers_both_short
#print axioms timers_both_possible_blocked
#print axioms timers_both_impossible_short
#print axioms run_timers_both_pos
#print axioms run_timers_both_blocked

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
