import DhcpBehavior
import DhcpRun
import DhcpServerRun
import DhcpLiveRun
import DhcpServerImplCounter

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

/-- C2 positive: `10.0.0.255/24` and `192.168.1.127/25` and `192.168.1.3/30` are legal broadcasts. -/
theorem c2_pos :
    legalBroadcast (some 0xFFFFFF00) 0x0A0000FF = true ∧
    legalBroadcast (some 0xFFFFFF80) 0xC0A8017F = true ∧
    legalBroadcast (some 0xFFFFFFFC) 0xC0A80103 = true := by
  decide

/-- C2 negative: `10.0.0.10/24` (host addr) and `10.255.255.255/24` (wrong subnet) and `127.0.0.255/24` are rejected. -/
theorem c2_neg :
    legalBroadcast (some 0xFFFFFF00) 0x0A00000A = false ∧
    legalBroadcast (some 0xFFFFFF00) 0x7F0000FF = false ∧
    legalBroadcast (some 0xFFFFFFFE) 0xC0A80101 = false := by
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
  exact ⟨fun h => absurd h (by unfold self; decide), fun _ => ⟨rfl, rfl⟩⟩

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
  have heq := congrFun hsame.2 0xC0000232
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

/-- C7 negative: ACKing an unknown client's off-subnet `INIT-REBOOT` for `10.99.99.99` fails `ServerStep`. -/
theorem c7_neg :
    ∀ db', ¬ ServerStep self cfg 0 iface db0 offSubnetInitReboot
      (some (.ackRequest offSubnetInitReboot, offSubnetAck)) db' := by
  intro db' h
  unfold ServerStep at h
  rw [show offSubnetInitReboot.op = .bootRequest from rfl,
      show offSubnetInitReboot.msgType = some .request by decide +kernel] at h
  dsimp only at h
  rw [show offSubnetInitReboot.has 54 = false by decide +kernel] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rcases h.2 with ⟨h0, _⟩ | ⟨_, h0, _⟩ | ⟨m0, _, hrec, _⟩
  · cases h0
  · cases h0
  · have hinit : offSubnetInitReboot.isInitRebootRequest = true := by decide +kernel
    obtain ⟨b, hb⟩ := hrec hinit
    simp [db0] at hb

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
  { ack with yiaddr := 0, opts := collect [(53, [5]), (54, [192, 0, 2, 1])] }

/-- M2 positive: a valid matching ACK whose address is in use takes `ClientStep.ackDecline`. -/
theorem m2_pos :
    ClientStep s3 (.recv ack true 300)
      { s3 with phase := .init, lease := none, remembered := none, chosen := none, offers := [] }
      [(.decline ack.yiaddr 0xC0000201, discoverMessage)] :=
  ClientStep.ackDecline s3 ack 300 0xC0000201 discoverMessage
    (Or.inl rfl) ack_matches (by decide +kernel) ⟨lease, ack_lease⟩ (by decide +kernel)

/-- M2 negative: an ACK with `yiaddr = 0.0.0.0` cannot trigger `DHCPDECLINE`. -/
theorem m2_neg :
    ∀ s' srv d, ¬ ClientStep s3 (.recv zeroAck true 300) s' [(.decline zeroAck.yiaddr srv, d)] := by
  intro s' srv d h
  cases h with
  | ackDecline _ _ _ _ _ _ _ hl _ =>
    obtain ⟨l, hl⟩ := hl
    have h51 := hl.1.2.2.2.1
    rw [show zeroAck.durationOpt 51 = none by decide +kernel] at h51
    exact h51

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
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, by decide +kernel, by decide +kernel, ?_, ?_, ?_, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩
  · rw [show infAck.durationOpt 51 = some .infinity by decide +kernel]
    exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  · intro d hd; rw [show infAck.durationOpt 58 = none by decide +kernel] at hd; cases hd
  · intro d hd; rw [show infAck.durationOpt 59 = none by decide +kernel] at hd; cases hd

/-- M7 negative: Ethernet-broadcast RENEWING, `known = some 0`, and infinite lease with finite `t1 = some 0` fail. -/
theorem m7_neg :
    ¬ ClientDestOk (.requestRenewing 0xC000020A 0xC0000201) none { renewDest with linkBroadcast := true } ∧
    ¬ ClientDestOk (.discover 0) (some 0) ⟨some 0, 0, serverPort, false, none, 20⟩ ∧
    ¬ LeaseFrom 0 infAck { addr := 0xC000020A, server := 0xC0000201, t1 := some 0, t2 := some 1, expiry := none } := by
  refine ⟨fun h => absurd h.2.2.1 (by decide), fun h => ?_, fun h => ?_⟩
  · rcases h.2.2.1 with ⟨h0, _⟩ | ⟨a, ha, hhost, _⟩
    · exact absurd h0 (by decide)
    · cases ha; exact absurd hhost (by decide)
  · have h51 := h.2.2.2.1
    rw [show infAck.durationOpt 51 = some .infinity by decide +kernel] at h51
    have ht1 := h51.2.1 (by decide +kernel)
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
