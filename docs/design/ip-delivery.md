# IP delivery: closing the "safety only" gap in `ip_meets_rfc` (design)

Owner, 2026-12-02: "also fix the ip is safety only thing".
Worktree `rebuild/claude-ip-delivery` at 0f5d678e29. Design only: no Lean or Rust edits are part of this commit.

## 0. What is really missing (read this first)

`IpLayerTop.ip_meets_rfc` (layers/ip/verification/IpLayerTop.lean:2562) proves `Machines.Calls.MeetsRfc` against
`Whole.whole` (layers/ip/verification/rfc-form/RfcFormIpHost.lean:1141). That is not pure safety. Three things in it already
force delivery:

- `MeetsRfc.arrive` (base/core/verification/LayerRfc.lean:723): every non-control arrival is taken by events `Whole` allows,
  and what goes up must match those events (`Kept.up`).
- `Recv4`'s `.none` case (rfc/ip/Ip/Spec/Transport.lean:292) is allowed only when the datagram is not deliverable, so
  an accepted whole datagram must go up.
- `Step.recv4` (RfcFormIpHost.lean:800) lets an IPv4 fragment be dropped only for the reasons in `FragDrop4`
  (RfcFormIpHost.lean:736): misaligned, longer than EMTU_R (`limit4`), or no free slot for a new key. `IpInv0.frozen`
  (IpLayerSend.lean:98) ties the native data room to `limit4`.

The gaps that remain, each checked against the native code (section 3):

- **G1. `HeldThen.held` lets `held` answer `none`** (LayerRfc.lean:692, field `held` at :697: `∃ o, m.held s = ok o ∧ ∀ x, o = some x → …`).
  After an arrival answered `Held`, a layer whose `held` returns `none` makes the join take `HeldThen.drop`, which the
  reading turns into `.releaseHeld`, the transport's own release. A reassembled datagram can vanish and the theorem
  still holds. The native code never does this (W3), but the theorem does not say so.
- **G2. IPv6 fragments may be dropped for any reason.** `Step.recv6` (RfcFormIpHost.lean:805) has no `FragDrop6`
  clause. A fragment walks to `.fragment`, so it is not `Accepted6`, so `Recv6 … .none` holds and `recv6` with `q' = q`
  allows a silent drop. This is the IPv6 half of "safety only", and the native code has three real drops it hides (F1, F2, F3).
- **G3. The RFC reassembly contracts are not stated about the layer.** `Ipv4ReassemblyContract`,
  `Ipv4TimedReassemblyContract`, and `Ipv6ReassemblyContract` (rfc/ip/Ip/Spec/ProtoSpec.lean:1359, 1409, 3165) are
  "not covered". `reasm4_delivers_rfc` and `reasm6_delivers_rfc` (IpLayerTop.lean:2643, 2763) start from a slot whose
  contents are assumed, not from fragments arriving.
- **G4. `#rfc_coverage` does not follow rfc-form readings.** `rfcReach` (tools/lean/acceptance/RfcAcceptance.lean:635)
  recurses only into `.rfc` constants. `Whole.whole` is `.framework`, so 54 rules that `ip_meets_rfc`'s statement does
  reach through `Whole.whole` are listed as "not covered". This is reporting, not missing proof.
- **G5. Profile.** RFC 1122 3.3.2 "EMTU_R … SHOULD be greater than or equal to the MTU" currently sits inside the RFC
  spec's `HostConfig.Valid.emtu4` (rfc/ip/Ip/Spec/HostRules.lean:449). By the 0b rule it belongs in a profile spec that
  refines the RFC spec. The reading `ipHostOf` sets `emtu4 := max 576 mtu` (RfcFormIpReading.lean:106), and `Ip::build`
  checks it (layers/ip/src/lib.rs:1465-1471), so at this commit the layer reassembles IPv4 up to the MTU.

N26 (8976-octet hold on a 9000 link) is on the batch line (page pool f07c3f086a, R2 fix). At this commit IPv4
reassembly up to `max(576, mtu)` is enforced by `FragDrop4` + `IpInv0.frozen` + the build check, and W1 finds no miss.
The batch must keep that agreement when the room becomes a page pool (section 5, open item O5).

### Changes to the top theorem's shape (owner OK needed before any lane starts; standing rule "tell him proof architecture")

1. **Core form, `Machines.Calls.HeldThen.held` must answer `some`** (closes G1). This changes `MeetsRfc` for every
   layer. Only IP answers `Held` today (no `Arrival::Held` outside layers/ip/src; `HeldThen` users: IpLayerTop.lean,
   base/core/verification/LayerOnTime.lean:202, LayerJoin.lean:167). TCP has no `Held`, so TCP-first does not apply. Cost: 2 IP
   proof sites, 2 generic core lemmas. Input count: no new open inputs; the native code already gives the fact (`V4HeldData.heldOk`, IpLayerV4Reasm.lean:243).
2. **RFC reading, `Step.recv6` gains `Frag6Input → FragDrop6`** (closes G2). This is RFC 8200 4.5 and 5 as written
   (MUST), so it goes in the reading, not the profile. It is false against the native code today (F1-F3). The three
   native fixes come first.
3. **New profile spec `rfc/ip/Ip/Profile/Reassembly.lean`** refining the RFC spec (G5), and **new contract theorems**
   `ip_reassembles4_rfc` / `ip_reassembles6_rfc` next to `ip_meets_rfc` (G3). They are corollaries of `ip_meets_rfc`'s proof
   (internal `IpRelCore`), not a second form of the top theorem.
4. **Acceptance tool: `rfcReach` unfolds `.framework` definitions** (G4). The acceptance check already unfolds them
   (RfcAcceptance.lean:27-33), so this makes coverage read the same statement the acceptance reads.

## 1. Classification of the 118 "not covered" rules

Classes: **(a)** an obligation on the IP layer that the top theorem should carry. (a1) needs a new statement and proof.
(a2) is carried by `Whole.whole` in its own words and needs a spec-side bridge lemma, which may have to be restated.
**(b)** a helper used inside other clauses, so coverage comes through its users. "via Whole" means the rule is reached
(textually, scripts below) from `Whole.whole`, which `ip_meets_rfc` states. These become covered by `ip_meets_rfc` after the G4 tool change. **(c)** other, with what it is.

Counts: (a) 7 (a1 3, a2 4); (b) 75 (54 via Whole, 10 configuration fields, 11 helpers of other rules); (c) 36.
The "via Whole" list came from a textual reachability script over rfc/ip/Ip/Spec and RfcFormIp*.lean. Confirm it with one
`#rfc_coverage` run after the tool change (step 2 of section 5).

| # | Rule | Class | Reason |
|---|---|---|---|
| 1 | Ipv4FragmentsComplete | b | Helper of Ipv4ReassemblyContract / Ipv4TimedReassemblyContract (the "complete set" premise). |
| 2 | Ipv4ReassemblyContract | a1 | RFC 1122 3.3.2 MUST reassemble (≥ 576) with a timeout; fixed-timeout case of #3 (Facts `fixedReassembler_contract`). |
| 3 | Ipv4TimedReassemblyContract | a1 | Same MUST, general deadline form; the layer's deadline is fixed (`first + reassembly_timeout_ms`). |
| 4 | Ipv4ReassemblyTimeoutReport | a2 | RFC 1122 3.3.2 MUST send Time Exceeded on timeout if fragment zero came; Whole's `expireReasm4` carries it with extra allowances (finding A2-1). |
| 5 | Ipv6Overlap | b | Helper of Ipv6Reassembly (Whole's frag6 uses its own `Overlap`). |
| 6 | Ipv6ReassemblyContract | a1 | RFC 8200 5 MUST reassemble packets up to 1500 octets; RFC 8200 4.5 procedure. |
| 7 | Ipv6ReassemblyReport | c | Both of its rules are SHOULDs (RFC 8200 4.5 Time Exceeded "should be sent"; no ICMP on overlap "should"). Whole's expireReasm6 already allows none and never reports an abandoned (overlap) set. No batch item commits to the SHOULD. |
| 8 | Icmp6RateLimited | b | via Whole: Reject6 / HandBack6 / expireReasm6 → Icmp6ReportFor. |
| 9 | Icmp6ErrorForbidden | b | via Whole: Icmp6ReportFor. |
| 10 | Ipv6HasError | b | via Whole: reject6, dropReasm6, controlOnly. |
| 11 | Icmp6ChecksumVerifies | b | via Whole: Accepted6 58 / Answer6. |
| 12 | ChecksumVerifies | b | via Whole: recv4 (WellFormed4) and send4. |
| 13 | Host.WellFormed4 | b | via Whole: recv4, frag4 (Accepted4, Frag4Input). |
| 14 | Host.Clean4 | b | via Whole: recv4, frag4. |
| 15 | Host.Whole4 | b | via Whole: recv4, frag4. |
| 16 | Host.IcmpAccepted4 | b | via Whole: icmp4 / completeReasmIcmp4 (Answer4). |
| 17 | Host.Addressed6 | b | via Whole: recv6, frag6, reject6. |
| 18 | Host.Accepted6 | b | via Whole: recv6, icmp6, completeReasm6. |
| 19 | Host.FirstHop | b | via Whole: send4, send6, out, outUnsent, reject6, handBack6. |
| 20 | routeMatches4 | b | Helper of LongestPrefixRoute4 (covered by IpLayerRoutes.lookup4_rfc). |
| 21 | routeMatches6 | b | Helper of LongestPrefixRoute6 (covered by lookup6_rfc). |
| 22 | validUnicast4 | b | Helper of AnyIpAccepts4, SourceSelect4, ip4PrefixMatches (covered). |
| 23 | validUnicast6 | b | Helper of AnyIpAccepts6 (covered). |
| 24 | rfc6724CandidateValid6 | b | Helper of Rfc6724SourceSelect6 (covered by select_source6_rfc). |
| 25 | Rfc6724Prefer6 | b | Helper of Rfc6724SourceSelect6 (covered). |
| 26 | ip4PrefixMatches | b | Helper of SourceSelect4 (covered by select_source4_rfc). |
| 27 | EchoReplyFor | b | via Whole: icmp4 → Answer4 → Icmp4AllowedAction. |
| 28 | Icmp4AllowedAction | b | via Whole: Answer4. |
| 29 | Icmp4ErrorFor | b | via Whole: Icmp4ErrorResponse (handBack4, expireReasm4, Answer4). |
| 30 | Icmp4ErrorForbidden | b | via Whole: Icmp4ErrorResponse. |
| 31 | Icmp4ErrorResponse | b | via Whole: handBack4, expireReasm4. |
| 32 | Icmp4ErrorSuppressed | b | via Whole: expireReasm4, Icmp4ErrorResponse. |
| 33 | Icmp4Quote | b | via Whole: Icmp4ErrorFor. |
| 34 | Icmp6AllowedAction | b | via Whole: icmp6 / completeReasmIcmp6 (Answer6). |
| 35 | Icmp6EchoReplyFor | b | via Whole: Icmp6AllowedAction. |
| 36 | Icmp6ErrorFor | b | via Whole: Icmp6ErrorResponse. |
| 37 | Icmp6ErrorResponse | b | via Whole: Icmp6ReportFor. |
| 38 | Icmp6ForwardReport | c | Router rule (RFC 4443 for forwarded packets); the layer has no forward event, so ip_meets_rfc already rules out forwarding. |
| 39 | Icmp6MessageAction | b | via Whole: Icmp6AllowedAction. |
| 40 | Icmp6NotForCongestion | c | "no ICMPv6 error for a packet dropped for congestion": the layer drops nothing for congestion; Whole has no such cause, so it holds vacuously. |
| 41 | Icmp6Quote | b | via Whole: Icmp6ErrorFor. |
| 42 | Icmp6RejectionReport | b | via Whole: Reject6. |
| 43 | Icmp6ReportFor | b | via Whole: Reject6, HandBack6, expireReasm6. |
| 44 | Icmp6SourceAddress | b | via Whole: Icmp6ErrorResponse. |
| 45 | Ipv4DeadlineTrace | b | Helper of Ipv4TimedReassemblyContract. |
| 46 | Ipv4DestinationOptions | a2 | RFC 1122 3.2.1.8(e) MUST (if Timestamp processing is implemented) stamp before passing up. False as typed against Whole and the native code under the reading (finding A2-2). |
| 47 | Ipv4DestinedForHost | b | via Whole: recv4 → Accepted4 → Addressed4 (bridge addressed4_iff). |
| 48 | Ipv4DfDiscardReport | c | Gateway rule (RFC 792/1191 for a forwarded DF datagram); host never forwards. |
| 49 | Ipv4ForwardedOptions | c | Router rule (options of a forwarded datagram). |
| 50 | Ipv4HostAccepts | b | via Whole: Accepted4 (hostDelivery4_accept). |
| 51 | Ipv4HostDelivery | b | via Whole: Recv4. |
| 52 | Ipv4HostMaySend | b | via Whole: send4 → Ipv4Built. |
| 53 | Ipv4IdentificationUnique | b | via Whole: send4 and out. |
| 54 | Ipv4IncompleteRouteAllowed | c | Router/forwarding rule (source-route forwarding); the host drops (Clean4 requires no incomplete route). |
| 55 | Ipv4MustNotFragment | c | Gateway rule (DF datagram over the next-hop MTU). Host sends are covered by Ipv4SendAtLimit. |
| 56 | Ipv4OriginatedOptions | b | via Whole: send4 → Ipv4Built. |
| 57 | Ipv4ReassemblyTimeoutRecommended | c | SHOULD range 60-120 s. The owner ruled Linux's 30 s on the batch (81310441b1), so no profile clause. |
| 58 | Ipv4RouterAlertAction | c | Router rule (isHost = true gives inspect = false). |
| 59 | Ipv4SourceInvalid | b | via Whole: Addressed4. |
| 60 | Ipv4TtlExpires | c | Router rule (TTL on forwarding). |
| 61 | Ipv4TtlForward | c | Router rule. |
| 62 | Ipv4WholeProcessing | a2 | RFC 6864 4.1 MUST ignore the ID of atomic datagrams, and whole datagrams bypass reassembly. Whole's recv4 has `q' = q` (reasm untouched); needs a bridge. |
| 63 | Ipv4WithinTimeout | b | Helper of Ipv4ReassemblyContract. |
| 64 | Ipv6AtomicProcessing | a2 | RFC 6946 4 MUST process an atomic fragment in isolation. Whole's `walk` skips an atomic Fragment header (HostRules.lean:1391) and recv6 has `q' = q`. The predicate's `out` (header removed) is false as typed for in-place delivery (finding A2-3). |
| 65 | Ipv6DestinedForNode | b | via Whole: Accepted6 → Addressed6 (addressed6_iff). |
| 66 | Ipv6Forward | c | Router rule. |
| 67 | Ipv6Fragmentation | b | via Whole: send6 (fragmenting disjunct). |
| 68 | Ipv6FragmenterContract | c | Liveness of a source fragmenter. The layer does not fragment IPv6 sends (`ipHostChoices.fragments6 := false`; send6 refuses tooLarge). It becomes (a1) if the batch's N16 (2ea5f8f1a0, fragment at the source) adds IPv6 source fragmentation (open item O6). |
| 69 | Ipv6HostDelivery | b | via Whole: Recv6 (hostDelivery6). |
| 70 | Ipv6IdentificationUnique | b | via Whole: send6, Answer6. |
| 71 | Ipv6MustNotForward | c | Router rule. |
| 72 | Ipv6NodeMaySend | b | via Whole: send6 → Ipv6Built. |
| 73 | Ipv6PacketPaddingPreferred | c | SHOULD on originated options; the layer originates no Hop-by-Hop or Destination options. |
| 74 | Ipv6PaddingPreferred | c | Same. |
| 75 | Ipv6PointToPointLoop | c | Router rule (helper of Ipv6Forward / Ipv6MustNotForward). |
| 76 | Ipv6RecommendedOrder | c | SHOULD on originated extension-header order; the layer originates none (no source fragmentation). |
| 77 | Ipv6ResponseRouting | c | MUST NOT reverse an unauthenticated Routing header; the layer never sends a Routing header (vacuous). |
| 78 | Ipv6RouterAlertAction | c | Router rule (finalDestination = true gives inspect = false). |
| 79 | Ipv6SourceInvalid | b | via Whole: Addressed6. |
| 80 | Ipv6Split | b | via Whole: send6 (fragmenting disjunct). |
| 81 | Ipv6UdpDefaultChecksum | c | UDP rule (RFC 8200 8.1); belongs to layers/udp's theorem. |
| 82 | Ipv6UdpDefaultSendChecksum | c | UDP rule; layers/udp. |
| 83 | Ipv6UdpReceiveChecksum | c | UDP rule; layers/udp. |
| 84 | Ipv6UdpSendChecksum | c | UDP rule; layers/udp. |
| 85 | Ipv6UdpZeroChecksumTo | c | UDP rule (helper of the two above); layers/udp. |
| 86 | Ipv6UpperPayloadFits | c | Upper-layer sizing rule (RFC 8200 8.3); no user in the spec; belongs to the transports. |
| 87 | JumboTcpMssReceived | c | TCP jumbogram rule (RFC 2675); TCP layer; jumbograms off (`jumbograms6 := false`). |
| 88 | JumboTcpMssSent | c | Same. |
| 89 | JumboTcpUrgentSend | c | Same. |
| 90 | OriginatedRecordRoute | c | Shape of a transport-composed option; no user in the spec; the layer's SEND carries no transport options (`ipSendOf.options := []`, RfcFormIpReading.lean:138). |
| 91 | OriginatedSourceRoute | c | Same. |
| 92 | OriginatedTimestamp | c | Same. |
| 93 | RecordRouteStep | c | Forwarding step (helper of Ipv4ForwardedOptions). |
| 94 | ReturnRouteRule | b | via Whole: Answer4 (Echo reply route). |
| 95 | ReturnSourceRoute | b | via Whole: Answer4. |
| 96 | SourceRouteStep | c | Forwarding step (helper of Ipv4IncompleteRouteAllowed). |
| 97 | StandardTime | b | via Whole: send4 (Ipv4OriginatedOptions). |
| 98 | StandardTimestamp | b | via Whole: send4. |
| 99 | StrictNextHopReachable | c | Forwarding (strict source route). |
| 100 | TimestampReplyFor | b | via Whole: Answer4 (timestamps branch). |
| 101 | TimestampStamped | b | via Whole: send4. |
| 102 | TimestampStep | b | via Whole: send4. |
| 103 | TimestampValue | b | via Whole: send4. |
| 104 | TunnelIngress | c | ECN tunnel ingress (RFC 6040); the layer has no tunnels. |
| 105 | v4ReplyTargetForbidden | b | via Whole: Answer4. |
| 106 | Icmp4ErrorContext.arrivalNetwork | b | Configuration field, set by `errorContext4` and read by Icmp4ErrorResponse. |
| 107 | Icmp4ErrorContext.requiredOptionAbsent | b | Configuration field; same. |
| 108 | Icmp4ErrorContext.srcIsBroadcast | b | Configuration field; same. |
| 109 | Ipv4Error.AllowedReport | b | via Whole: Icmp4 error rules. |
| 110 | Ipv4HostConfig.directedBroadcast | b | Configuration field (hostAddresses), read by Ipv4DestinedForHost and expireReasm4. |
| 111 | Ipv4HostConfig.memberOf | b | Configuration field; read by Ipv4DestinedForHost. |
| 112 | Ipv4HostConfig.ownAddress | b | Configuration field; read by Ipv4DestinedForHost. |
| 113 | Ipv6Error.AllowedReport | b | via Whole: Reject6. |
| 114 | Ipv6NodeAddresses.memberOf | b | Configuration field (nodeAddresses); read by Ipv6DestinedForNode. |
| 115 | Ipv6NodeAddresses.ownAnycast | b | Configuration field; read by Icmp6 rules (anycast6 is `fun _ => false`). |
| 116 | Ipv6NodeAddresses.ownUnicast | b | Configuration field; read by reject6 / handBack6 / Icmp6SourceAddress. |
| 117 | Ipv6NodeAddresses.ownUnicastOnIface | b | Configuration field; read by Icmp6EchoReplyFor (set to all of own6; noted in Acceptance). |
| 118 | Ipv6NodeAddresses.unicastDst | b | via Whole: Icmp6SourceAddress. |

## 2. Statements for each (a) rule, and the native code they rest on

### 2.1 G1: `HeldThen.held` answers `some` (core form; enables all delivery below)

base/core/verification/LayerRfc.lean:697, field `held` of `HeldThen`, new text:

```lean
  held : ∃ x, m.held s = ok (some x) ∧
    (∃ s' es, m.HoldsInst.release s now none = ok s' ∧
      Rel s' (l ++ es) (h ++ [.up (.record x)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
    ∀ why, backUp why x → ∃ k, m.held_refused s why = ok k ∧
      ∃ s' es, m.HoldsInst.release s now (some k) = ok s' ∧
        Rel s' (l ++ es) (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)
```

Native code: `Arrival::Held` is answered only when `held` is `Some`. IPv4: layers/ip/src/v4.rs:968-970. IPv6:
layers/ip/src/v6.rs:661-663. `Holds::held` (layers/ip/src/lib.rs:1678) reads the same slot with the same host state.

### 2.2 G2: `Step.recv6` drops a fragment only for `FragDrop6` (RFC reading, RFC 8200 4.5 and 5 MUST)

RfcFormIpHost.lean, next to `Frag4Input` / `FragDrop4`:

```lean
/-- An IPv6 fragment `frag6` can take: well formed, to this node, its walk reaching a Fragment header that
passes RFC 8200 4.5's per-fragment checks (`Queueable`). -/
def Frag6Input (cfg : HostConfig) (p : List UInt8) : Prop :=
  WellFormed6 p ∧ Addressed6 cfg p ∧ ∃ position field,
    walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field ∧
    Queueable cfg p (limit6 p) position

/-- RFC 8200 5: "A node must be able to accept a fragmented packet that, after reassembly, is as large as 1500
octets"; the only reasons a fragment `frag6` could take may be discarded instead: the reassembled packet (its
Per-Fragment headers, `position` octets, then the Fragmentable Part up to this fragment's end) would be longer
than the node's reassembly limit `cfg.emtu6` (≥ 1500, `HostConfig.Valid.emtu6`), or it would start a new packet
while every reassembly resource is in use. -/
def FragDrop6 (cfg : HostConfig) (q : State) (p : List UInt8) : Prop :=
  ∀ position field, walkFrom cfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment position field →
    cfg.emtu6 < position + (piece6 p (limit6 p) position).finish ∨
    ((∀ r, (Key.v6 (source6 p) (destination6 p) (fragId p position), r) ∉ q.reasm) ∧
      q.slots ≤ q.reasm.length)
```

and in `Step`:

```lean
  | .recv6 p group out, q' =>
      ((Recv6 cfg p group out ∧ (¬ ∃ position, Accepted6 cfg p 58 position) ∧
          (Frag6Input cfg p → FragDrop6 cfg q p)) ∨
        (ch.jumbograms6 = false ∧ out = .none ∧ 2 ^ 32 ≤ limit6 p)) ∧ q' = q
```

The native code it rests on: `gather` (layers/ip/src/v6.rs:574) drops at v6.rs:589-594 (`data.is_empty()`,
`at_f > HEAD`, `data.len() > data_max`, `start > data_max - data.len()`), and at the slot search (`slot_for`, v4.rs:940:
no free slot, or the key abandoned). Abandoned keys are already a `frag6` event (`bad` branch), not a drop. **False
against the native code today**: F1, F2, F3 in section 3 are drops with no `FragDrop6` reason. The native fixes come first.

### 2.3 G5: the profile (rfc/ip/Ip/Profile/Reassembly.lean, new, imports Ip.Spec.ProtoSpec only)

```lean
/-- RFC 1122 3.3.2 (SHOULD, profile): "EMTU_R … SHOULD be greater than or equal to the MTU of the connected
network(s)". Every complete set within its deadline whose datagram is at most `emtu` octets is delivered. -/
def Ipv4DeliversUpTo (emtu : Nat) (deadline : List (Nat × Ipv4Datagram) → Nat)
    (reasm : Nat → List (Nat × Ipv4Datagram) → Option Ipv4Datagram) : Prop :=
  ∀ now fs tdl first, Ipv4DeadlineTrace deadline fs → (∀ a ∈ fs, a.1 ≤ now) → now < deadline fs →
    Ipv4FragmentsComplete (fs.map Prod.snd) tdl →
    (∀ f ∈ fs.map Prod.snd, ∃ b, ¬ Ipv4MustReject b ∧ ipv4Meaning b = some f) →
    (∀ f ∈ fs.map Prod.snd, f.header.mf = true → f.payload.length % 8 = 0) →
    ¬ (0 ∈ fs.map (fun f => f.2.header.tos.toNat % 4) ∧ 3 ∈ fs.map (fun f => f.2.header.tos.toNat % 4)) →
    first ∈ fs.map Prod.snd → fragStart first = 0 →
    first.header.ihl.toNat * 4 + tdl ≤ emtu → ∃ r, reasm now fs = some r

/-- The profile reassembler: the RFC contract, delivering up to `emtu`. -/
structure Ipv4ReassemblyProfile (emtu : Nat) (deadline) (reasm) (retained) : Prop where
  rfc : Ipv4TimedReassemblyContract deadline reasm retained
  upTo : Ipv4DeliversUpTo emtu deadline reasm

/-- RFC 8200 5 gives 1500; the profile raises it to the configured room. -/
def Ipv6DeliversUpTo (cfg : Ipv6Config) (dropDuplicates : Bool) (emtu : Nat)
    (reasm : List Ipv6Fragment → Option Bytes) : Prop :=
  ∀ fs r, (∀ f ∈ fs, Ipv6FragmentOf cfg f.wire f) →
    (∀ f ∈ fs, ¬ Ipv6HasError cfg f.wire .firstFragmentIncomplete) →
    ¬ ((∃ f ∈ fs, v6TrafficClass f.perFragment % 4 = 0) ∧ (∃ f ∈ fs, v6TrafficClass f.perFragment % 4 = 3)) →
    Ipv6Reassembly dropDuplicates fs r → r.length ≤ emtu → ∃ r', reasm fs = some r'

structure Ipv6ReassemblyProfile (cfg) (dropDuplicates) (emtu) (reasm) : Prop where
  rfc : Ipv6ReassemblyContract cfg dropDuplicates reasm
  upTo : Ipv6DeliversUpTo cfg dropDuplicates emtu reasm

/-- RFC 1122 3.3.2 SHOULD, moved here from `HostConfig.Valid.emtu4` (which keeps `576 ≤ cfg.emtu4`). -/
def HostConfig.Profile (cfg : HostConfig) : Prop := cfg.mtu4 ≤ cfg.emtu4
```

Refinement lemmas in the same file: `Ipv4DeliversUpTo.delivers_576 : 576 ≤ emtu → Ipv4DeliversUpTo emtu d r → (delivers_576 of the RFC contract)`,
and the IPv6 analogue for 1500. They let the contract theorems prove the RFC field from the profile field.

### 2.4 G3: the contract theorems (a1, rules 2, 3, 6)

New file layers/ip/verification/IpLayerReasmContract4.lean (and …6.lean). Binders as in `ip_meets_rfc`, with no
verification constants in the statement. The reassembler is the layer from its built state `s₀`: the contract
is about one key's fragments in isolation (its "input is the fragments of one key"). Other traffic around them
is covered by `ip_meets_rfc` after G1/G2.

```lean
/-- The layer as RFC 1122 3.3.2's reassembler: from `s₀`, the octets `enc f` of each fragment arrive (unicast) in
order at their times; the datagram handed up (`held` after `Held`) at the last arrival, read by `ipv4Meaning`.
Defined on one key's fragments, at or after the last arrival and before the deadline; `none` elsewhere. -/
def layerReasm4 (mem …) (s₀ : Ip …) (enc : Ipv4Datagram → Bytes) (timeout : Nat) :
    Nat → List (Nat × Ipv4Datagram) → Option Ipv4Datagram
def layerRetained4 … : Nat → List (Nat × Ipv4Datagram) → List (Nat × Ipv4Datagram)  -- the fragments the slot of the key still holds

theorem ip_reassembles4_rfc (…same binders as ip_meets_rfc…)
    (start : Ip.build mem config limits arenas addrs4 addrs6 groups4 groups6 = ok (some s₀))
    (enc : Ipv4Datagram → Bytes) (henc : ∀ f, ipv4Meaning (enc f) = some f) :
    let host := (RfcFormIpReading.ipHostOf … config … addrs4 … ).hostAddresses   -- Ipv4HostConfig
    Ipv4ReassemblyProfileFor host (max 576 config.mtu.val)
      (fixedDeadline config.reassembly_timeout_ms.val)
      (layerReasm4 mem s₀ enc config.reassembly_timeout_ms.val)
      (layerRetained4 mem s₀ enc config.reassembly_timeout_ms.val)
```

`Ipv4ReassemblyProfileFor host` is `Ipv4ReassemblyProfile` with one extra premise on each `delivers` clause:
`∀ f ∈ fs.map Prod.snd, Ipv4HostAccepts host true f`. **This is a restatement of the RFC contract for a host.** Old text:
the contract quantifies over every fragment set. New text: the same, for sets addressed to this host from a valid
source with no incomplete source route. Run that shows the old text false for any host: W9 (fragments to 10.0.0.9
are not delivered, as RFC 1122 3.2.1.3 requires). `Ipv4ReassemblyContract` (rule 2) follows from rule 3 through Facts
`fixedReassembler_contract` (rfc/ip/Ip/Facts/Reassemble4.lean:155).

```lean
theorem ip_reassembles6_rfc (…) (start : …) (enc : Ipv6Fragment → Bytes) (henc : ∀ f, enc f = f.wire) :
    Ipv6ReassemblyProfileFor (nodeAddresses host) (protocolConfig6 host) true
      (max 1500 config.mtu.val) (layerReasm6 mem s₀)
```

Again with the destination premise (`Ipv6DestinedForNode`, `¬ Ipv6SourceInvalid`). Plus a second restatement, of
`Ipv6Reassembly`'s window: old `∀ a ∈ fs, ∀ c ∈ fs, c.arrival ≤ a.arrival + 60` (whole seconds), new
`c.arrival < a.arrival + 60`. Run: W8. Fragments 59,999 ms apart are delivered; 60,000 ms apart are not (the native
code and Whole's `now < r.first + timeout cfg k` both treat "within 60 seconds" as strict). The old text demands
delivery at exactly 60 s. Owner sees old and new text before the spec edit.

Native code these rest on. IPv4: `fragment` v4.rs:869-935 (drops 885, 888, 907, 914, 918), `slot_for` v4.rs:940,
`reassembled` v4.rs:955-998 (mtu check 958, rejoin 963, Held 968), `held` v4.rs:1005, `Reassembly::{open, place, ends, mark_ecn,
complete, hold, release}` layers/ip/src/reasm.rs:258-474, build check lib.rs:1465-1471. IPv6: `gather` v6.rs:574,
`reassembled` v6.rs:653-663, `held` v6.rs:713; same reasm.rs functions.

### 2.5 (a2) bridges

All are spec-side lemmas in rfc/ip/Ip/Facts (or a small `Ip/Facts/WholeBridges.lean` importing RfcFormIpHost), over
`Whole.Step` runs, so `ip_meets_rfc` covers them once G4 lands. No layer proof.

- **Ipv4WholeProcessing (62)**: `Step … (.recv4 p link out) q' → Whole4 p → q'.reasm = q.reasm`, stated as
  `Ipv4WholeProcessing (heldOf q) d d (heldOf q')` with `d = ipv4Meaning p`. Native: v4.rs `deliver` never touches
  `reasm` for a whole datagram (only `fragment` does).
- **Ipv6AtomicProcessing (64)**: finding A2-3. As typed, `out` removes the Fragment header; the layer delivers in place
  (test `an_atomic_ipv6_fragment_goes_up_in_place`, layers/ip/tests/fragments.rs:427: `start` 48 past the Fragment
  header). Restated (old/new to the owner): the isolation conjunct only, `remaining = held`, from `Step.recv6` with
  `walk` skipping the atomic header (HostRules.lean:1391-1392). RFC 6946 4's MUST is the isolation. "should be
  reassembled from the contents of that sole fragment" is a SHOULD, and in-place delivery meets it.
- **Ipv4ReassemblyTimeoutReport (4)**: finding A2-1. Whole's `expireReasm4` (RfcFormIpHost.lean:967) allows
  `owe = []` when `q.ring ≤ q.owed.length` (reply ring full) or when no first hop exists. `Ipv4ReassemblyTimeoutReport`'s `none`
  case allows neither. The bridge is false as typed for logs where the ring is full. Native code: `end_slot` lib.rs:1600-1610
  and `timed_out` v4.rs:1071-1101 push to the ICMP ring, which drops when full (icmp.rs QUEUE = 2; batch N13 makes the ring size
  configurable but keeps "full ring drops"). The bridge as provable: "every `expireReasm4` with fragment zero, room in the ring
  and a first hop owes the Time Exceeded `Ipv4ReassemblyTimeoutReport` asks". **Needs the owner's ruling** on whether the
  ring-full and no-first-hop allowances stay in the RFC reading (RFC 1122 3.3.2 states no exception).
- **Ipv4DestinationOptions (46)**: finding A2-2. `ipHostChoices.timestampOption := true` (RfcFormIpReading.lean:120). With
  Timestamp processing implemented, RFC 1122 3.2.1.8(e) says the destination "MUST (if possible) add the current timestamp …
  before passing the option to the transport layer". Whole's `Recv4` passes options as received (`passedOptions4`,
  Transport.lean:209). The native code writes no timestamp (no Timestamp write in layers/ip/src; protocols/ip/src/ip.rs:342
  only checks structure). False as typed against both. **Needs the owner's ruling**; no statement is proposed here.

## 3. Checks against the native code (runs)

Witness program: /home/souvik/Projects/amlalabs/.fictionet-comp-work/claude-ip-delivery/target/ip-delivery-witness/src/main.rs
(standalone crate under the ignored `target/`, depends on layers/ip by path; not committed, since this step makes no Rust
edits). Run:

```
cd target/ip-delivery-witness && CARGO_TARGET_DIR=../witness-build cargo build --release && ../witness-build/release/ip-delivery-witness 3000
```

Layouts are the smallest `Ip::build` accepts for the MTU (`data_max = ceil8(max(576, mtu) - 20)`), 1-4 slots, timeout
30-90 s. W1 uses random 8-aligned cuts, random order, duplicate/overlap copies with the same data (IPv4), up to slots-1
other incomplete datagrams open, and arrivals spread inside the timeout. Output at 0f5d678e29, 3000 seeds per MTU:

```
W5 smallest data_max build accepts at mtu 1280 with IPv6: 1264
W5 1500-octet IPv6 packet in 2 fragments: first Done, last Done
W6 236-octet IPv6 packet, 96-octet Hop-by-Hop before the Fragment header: first Done, last Done
W7 IPv6 last fragment with no data: first Done, last Done
W7b IPv4 last fragment with no data: first Done, last Held
W8 IPv6 fragments 59999 ms apart: first Done, last Held
W8 IPv6 fragments 60000 ms apart: first Done, last Done
W9 IPv4 fragments to 10.0.0.9 (not ours): first Done, last Done
W6b same with an 80-octet Hop-by-Hop: first Done, last Held
v4 mtu 576: runs 2692 delivered 2692 missed 0 early 0 wrong 0 held_none 0 spread_delivered 0
v4 mtu 1280: runs 2719 delivered 2719 missed 0 early 0 wrong 0 held_none 0 spread_delivered 0
v4 mtu 1500: runs 2694 delivered 2694 missed 0 early 0 wrong 0 held_none 0 spread_delivered 0
v4 mtu 4000: runs 2716 delivered 2716 missed 0 early 0 wrong 0 held_none 0 spread_delivered 0
v4 mtu 9000: runs 2717 delivered 2717 missed 0 early 0 wrong 0 held_none 0 spread_delivered 0
v6 mtu 1280: runs 2600 delivered 1641 missed 959 early 0 wrong 0 held_none 0
  first miss: v6 mtu 1280 n 1387 pieces 2 result Done
v6 mtu 1500: runs 2622 delivered 2622 missed 0 early 0 wrong 0 held_none 0
v6 mtu 9000: runs 2630 delivered 2630 missed 0 early 0 wrong 0 held_none 0
```

What the runs settle:

- **G1 / 2.1**: `held_none 0` over every `Held` answer (20,431 in the run above). True on the native code.
- **IPv4 contract / 2.4**: W1 holds up to EMTU_R = max(576, mtu) at 576-9000 (no miss, no early, no wrong octets). W4
  (last needed fragment one timeout late) never delivers (`spread_delivered 0`). W9 shows why the destination premise is needed.
- **IPv6 contract / 2.2 / 2.4**: false today, three native bugs:
  - **F1**: `Ip::build` accepts `data_max` 1264 at MTU 1280 with IPv6 addresses (lib.rs:1465-1471 checks only IPv4's
    EMTU_R). A 1500-octet IPv6 packet in fragments is never reassembled (W5; 959 of 2600 runs at MTU 1280). This breaks RFC 8200 5
    MUST. `Limits::data_max`'s own doc (layers/ip/src/memory.rs:55-57) says "1500 for IPv6".
  - **F2**: Per-Fragment headers longer than `HEAD` = 128 octets (reasm.rs:22; drop at v6.rs:590 `at_f > HEAD`) are never
    reassembled: a 236-octet packet with a 96-octet Hop-by-Hop header is lost (W6). With 80 octets it is delivered (W6b). RFC 8200 5 MUST (≤ 1500).
  - **F3**: an IPv6 fragment with no data is dropped (v6.rs:589 `data.is_empty()`). When it is the last fragment (M = 0) it
    carries the packet's end, so the packet is never reassembled (W7). IPv4 delivers the same case (W7b).
- **Window restatement / 2.4**: W8.

Native fixes, each with a failing-first test in layers/ip/tests/fragments.rs (they fail now, as W5-W7 show):

- F1 `a_1500_octet_ipv6_packet_in_fragments_is_reassembled_whatever_the_link_mtu`: build with the smallest `data_max`
  `Ip::build` accepts at MTU 1280 with an IPv6 address, then reassemble a 1500-octet packet. Fix: `Ip::build` refuses a layout
  whose data room cannot hold a `max(1500, mtu)`-octet IPv6 packet's Fragmentable Part.
- F2 `ipv6_per_fragment_headers_over_128_octets_are_reassembled`: W6. The fix must hold the Per-Fragment headers of any packet
  of at most EMTU6 octets.
- F3 `an_ipv6_last_fragment_with_no_data_completes_the_packet`: W7.

After the fixes: rerun the witness (expect `v6 mtu 1280 … missed 0`, W5/W6/W7 `Held`). Then run a checker for 2.2: every
native IPv6 drop of a `Frag6Input` packet meets `FragDrop6` (extend W2 to log each `Done` on a fragment with its reason and
compare it with `FragDrop6`'s two reasons). Regenerate the Aeneas translation (`cargo xtask aeneas`) after the fixes.

## 4. Proof plan per item

### 4.1 G1 (core form)
- base/core/verification/LayerRfc.lean:697 field `held` as in 2.1. Generic consumers: `HeldThen.within` (LayerOnTime.lean:202)
  and `HeldThen.on` (LayerJoin.lean:167). The new field implies the old, so each proof gains one `obtain ⟨x, hx, …⟩` step.
- IP: `heldThen_v4` (IpLayerTop.lean:923) and `heldThen_v6` (IpLayerTop.lean:1582). Each already proves `hheld_ok : held … = ok (some hd.u)` (IpLayerTop.lean:980, 1287).
  The `held` field becomes `⟨hd.u, hheld_ok, …⟩`. No invariant change. 2 sites, by hand.

### 4.2 G2 (recv6 `FragDrop6`) — after F1-F3 and regeneration
- Invariant clause: `IpInv0.frozen` (IpLayerSend.lean:98) gains the IPv6 room:
  `(hostOf c e4 e6 g4 g6).emtu6 ≤ s.reasm.data_max.val + 40` plus whatever F2's fix adds (Per-Fragment room). It reads only
  `data_max` and the configuration, which no call writes.
- Frame: `IpInv0.frozen_of` (IpLayerSend.lean:190) is the frame for `frozen`. Its signature already takes `hd : s'.reasm.data_max = s.reasm.data_max`.
  Extend its conclusion and proof; its 26 call sites (15 files) do not change. Convert the 2 full constructions
  `frozen := ⟨…⟩` (IpLayerTop.lean:957, 1264) to `frozen_of` in the same edit (frame first). Producer: IpLayerBuild.lean:939,
  hand proof from the new build check (F1).
- Step proofs: the IPv6 arrival proofs that answer `recv6` for a fragment (IpLayerV6.lean / IpLayerV6Reasm.lean drop branches
  for v6.rs:589-594 and `slot_for = count`) prove `Frag6Input → FragDrop6`. Size drop: `finish > data_max` and `frozen` give
  `emtu6 < position + finish`. Slot drop: `frozen.1` (`q.slots = count`) and `ReasmInv` give the slot reason. Every other `recv6`
  site (non-fragment packets) proves `¬ Frag6Input` from the walk result. Find all sites by grep for the `recv6` constructor in
  layers/ip/verification, convert them in one scripted pass (`Frag6Input` negation lemma `not_frag6Input_of_walk` applied
  uniformly), one build of the edited modules, then hand-fix the drop branches.
- Spec-side lemmas (new small file rfc-form or Ip/Facts): `not_frag6Input_of_walk`, `fragDrop6_of_long`, `fragDrop6_of_full`.

### 4.3 G5 (profile)
- New rfc/ip/Ip/Profile/Reassembly.lean (2.3) and lakefile glob `Ip.Profile`. Move `cfg.mtu4 ≤ cfg.emtu4` out of
  `HostConfig.Valid.emtu4` into `HostConfig.Profile`. Uses of `Valid.emtu4.2`: grep, then one scripted pass to the profile lemma
  (`ipHostOf` proves it from `emtu4 := max 576 mtu`).

### 4.4 G3 (contract theorems)
- Spec-side (no layer): `Whole.frag4_finishes` (a run of `frag4` events over a complete set reaches `Finished` and sets
  `held := some k`). `Whole.reassembly4_of_complete`: `Finished` + `Reassembles` + `ReassemblyEcn` give
  `Ipv4Reassembly fs (ipv4Meaning (reassembledEcn4 …))`, reusing what `reasm4_delivers_internal` (IpLayerV4Reasm.lean:1836)
  already derives. Same for IPv6 (`rebuildEcn6`, `Ipv6Reassembly`).
- Layer side: induction over the arrivals, using `ip_meets_rfc_aux`'s internal relation (`IpRelCore`, available inside
  layers/ip/verification). Each fragment arrival's events are `frag4` (not `recv4`: `FragDrop4` is excluded by alignment,
  `≤ emtu` and a free slot in `s₀`). At the completing arrival, `IpInv0.heldNone` (IpLayerSend.lean:94) rules out `Done`, so the
  answer is `Held`. G1 gives `held = some x`, and the reading's `up` (`ipReadDg4`) gives `x`'s octets = `full`. No new invariant.
- `sound`/`expires`/`retained` follow from `OnTime` and `expireReasm4` (deadline `first + timeout`), plus the `Ipv4DeadlineTrace` gate in `layerReasm4`'s definition.
- Files: IpLayerReasmContract4.lean, IpLayerReasmContract6.lean (one topic each, each under 1,000 lines), importing
  IpLayerTop's internals only through a small lemma file (`IpLayerRelFacts.lean`) holding the `IpRelCore` facts they use,
  not IpLayerTop itself.
- Then retire `reasm4_delivers_rfc` / `reasm6_delivers_rfc`. They start from assumed slot contents and are subsumed.
  Plan 3b had them restated for the page pool anyway.

### 4.5 G4 (coverage tool)
- RfcAcceptance.lean:635 `rfcReach`: also recurse into `.framework` definitions (as acceptance check 1 does). One Acceptance
  build of layers/ip shows which rows now resolve. Switch the 64 rows of class (b) via Whole and configuration fields to
  `=> IpLayerTop.ip_meets_rfc` in one scripted edit. The 11 helper rows of covered theorems go to their user's theorem (e.g.
  `routeMatches4 => IpLayerRoutes.lookup4_rfc`). The tool reports any wrong row ("does not mention"), so wrong rows cannot land.
  Other layers' Acceptance files (tcp, link, udp) gain coverage the same way. Their rows are not edited in this unit.

## 5. Order of work, and what stays open

1. Owner OK on the four shape changes in section 0 (core `HeldThen`, `recv6` clause, profile file, coverage tool), and rulings
   on A2-1 (ring-full / no-first-hop Time Exceeded allowance), A2-2 (timestamp option stamping), and the two restatements
   (destination premise on the contracts, `Ipv6Reassembly` 60 s window strict).
2. G4 tool change + scripted row switch (independent of everything else; no proof). One Acceptance build.
3. Native F1, F3 (small), then F2 (slot layout). Failing-first tests, fixes, witness rerun, `FragDrop6` checker run,
   Aeneas regeneration. F2 changes the slot layout that IpLayerReassemble.lean (5,761 lines) reads. Land it with the batch's
   page-pool restatement of the reassembly invariants (plan 3b), not before, so those files are restated once.
4. G1 core form + the 2 IP sites + 2 core lemmas.
5. G5 profile file and the `Valid.emtu4` move.
6. G2: `frozen` clause via `frozen_of` (frame first), the scripted `recv6` pass, hand proofs at the drop branches.
7. G3: spec-side lemmas, then the two contract theorems and their Acceptance rows; retire the slot-state theorems.
8. (a2) bridges: Ipv4WholeProcessing, Ipv6AtomicProcessing (restated), Ipv4ReassemblyTimeoutReport (per ruling).
9. Full closure check once, before READY.

Open after this design:

- **O1** A2-1 and A2-2 need rulings. Until then rows 4 and 46 stay "not covered".
- **O2** The join's `HeldThen.drop` choice (release without taking `held`) is the stack's decision. The stack delivery
  theorem (plan section 4: "delivered unless the medium drops it") must show the join takes `held` whenever the layer above
  accepts the record. Not an IP item.
- **O3** The contract theorems start from `s₀` (one key in isolation, as the contract is phrased). Interleaved traffic is
  covered by `ip_meets_rfc` after G1/G2, not by a contract-shaped statement. Slot exhaustion by other keys stays an allowed drop
  (`FragDrop4`/`FragDrop6` second reason).
- **O4** IPv6 F2's fix shape (header room per slot) is for the native lane; the requirement is in section 3.
- **O5** Batch page pool (f07c3f086a) and R2: `emtu4` must come from the configuration (`ipHostOf`'s `emtu4 := max 576 mtu`
  becomes the configured room), `Ip::build` must check that the pool holds one datagram of `emtu4`, and `IpInv0.frozen` restates
  `limit4 ≤ room`. That is the configuration-agreement clause that would have caught N26.
- **O6** N16 (source fragmentation, 2ea5f8f1a0): if it lands, IPv4 `Ipv4SendAtLimit`'s refusal and IPv6
  `Ipv6FragmenterContract` (row 68) become (a1) profile clauses. Not checked here, because the native code at this commit
  does not fragment sends.
- **O7** Ipv6ReassemblyReport (row 7) and Ipv4ReassemblyTimeoutRecommended (row 57) are SHOULDs with no batch commitment.

## 6. Rules every proof lane on this work follows (in full)

- Never push to any remote. Branches stay local; AGY integrates them.
- Frame first. Before any Lean edit, ask whether a frame lemma or builder does it, and if so use it in that same edit. A step states only the fields it changes; the rest come from the frame. Never add a field by hand to a full construction, and never write `field := sorry` there. Any full construction you touch for any reason gets converted to frame form in that edit.
- Script mechanical edits, never by hand. A new invariant field (or conjunct, renamed lemma, extra premise, changed signature) is mechanical at every site whose step does not change what it reads. Find all sites with grep, convert ALL of them in ONE Python pass (frame / builder call naming the changed parts), then ONE build of the edited modules, then hand-fix the few failures. Hand proofs only at the steps that really change the field. If an invariant has no frame lemma, write one first, before adding the clause.
- Check before proving. Check every new statement or helper invariant against the native code (witness or checker run) before proving its producers.
- Correct over cheap. Never change stack behavior to dodge an invariant. A native guard is fine only when it IS the RFC behavior.
- Never weaken, narrow or move a statement to make it provable. If it is too hard, say "not proved" and why. A statement false as typed may be restated: post the old and new text and the run that shows it false.
- Use `sorry` freely while working, so one build shows every error. Work posted READY has no sorry, admit, axiom, native_decide, or raised heartbeats or search limits.
- Speed. While iterating, build only the modules you edited and try proofs in the Lean REPL (grind first). Run independent checks at the same time. Run the full closure check once, right before READY.
- Regenerate the Aeneas translation yourself after a native fix. Native changes only with a failing-first test.
- Many small Lean files, no large ones: one topic per file, never past about 1,000 lines. Each file imports only what it uses, so files build in parallel rather than in a chain; a step proof never imports another step's proof file just to reuse a lemma (move the lemma to a small lemma file).
- Kill processes only by PID (never pkill -f). No git stash. Never run XDP/AF_XDP/vfio on the host or touch host networking.
- Run builds, checks and tests in the foreground and wait for them; no background work. Spawn your own subagents if parallel work helps, and give each one these rules in full.
