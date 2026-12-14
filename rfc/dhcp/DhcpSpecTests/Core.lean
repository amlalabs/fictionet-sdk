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


end SpecTests
end Dhcp
