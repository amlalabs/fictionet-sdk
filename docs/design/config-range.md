# TCP top theorems over every native configuration: design

Branch rebuild/claude-config-range at 0f5d678e29 (the tip of rebuild/claude-finish-hsend, "Build fixes
for Codex's projection cleanup on top of the hsend base"; main 57f93abd32 is an ancestor). Design only:
no Lean or Rust is edited here. Owner, 2026-12-02: "the range over config ... I explicitly asked for that
earlier. Its not a post proof thing it needs to be done now." So this work is exempt from the
deferred-work batch hold (plans/deferred-work-20261128.md 0b item (1), 2i, step 5).

## 0. What is pinned today

- `TcpLayerTop.tcp_meets_rfc` (layers/tcp/verification/TcpLayer/Top/CallForm/TcpMeetsRfc.lean:523) already takes any
  `cfg : EndpointConfig` and any `cfgOf`, with no premise. It is the `Api.none` theorem: no user call, so
  no connection opens. Nothing to change there. `NetTop.net_meets_rfc` / `net_on_time` pass its `tcfg`
  through unchanged.
- `TcpLayerTopAssemblyDischarges.tcp_meets_rfc_discharged` (TcpLayer/Top/Assembly/Discharges/TcpMeetsRfcDischarged.lean:239) is
  the open-API theorem. Its spec side is `tcpHostForm config.receive_bytes key`
  (layers/tcp/verification/rfc-form/RfcFormTcpReading.lean:474), which fixes `tcpEndpointConfig` (:449) and
  `tcpLocalConfigOf` (:414). `NetTop.net_meets_rfc_open` / `net_on_time_open` (net/verification/NetTop.lean:95,
  :134) and `StackHeadlineJoin(Core)` (stack/verification/StackHeadlineJoin.lean:402, :523;
  StackHeadlineJoinCore.lean:1270, :1290, :1400) use the same `tcpHostForm`.
- The reading also holds a literal: `tcpSettingAsk (.HopLimit .Default) = .setTtl 64`
  (RfcFormTcpReading.lean:195).
- The proofs pin the native side to the same constants: `rtt_min_floor` (TcpLayer/Inv/TopInv/OfFrame.lean:722:
  `row.rtt_config = {granularity 1, initial_rto 1000, minimum 1000, maximum some 60000}`),
  `ConnectedRttBounds.rto_min/rto_max` (:4413-4414: `1000 ≤ rto ≤ 60000`), `SavedRestoreWf.rtt_config`
  and `.r2_syn_ms = 180000` (:3861-3864), `RowsInv.retrans_limits_wf` (`r2_syn_ms = 180000`).

`EndpointTrace` (rfc/tcp/TcpProtoSpec/Endpoint.lean:8270) has `cfg.Valid` as a conjunct, so the open-API
theorem needs `(endpointConfigOf ..).Valid` for every native configuration that starts a host.

## 1. Every EndpointConfig field: where the native stack takes it

The native host's configuration today is `memory::Config` (layers/tcp/src/memory.rs:36: `connections`,
`receive_bytes`, `send_bytes`, `runs`, `resets`) and the key given to `Tcp::new` (lib.rs:544). None of
the endpoint values below is in it. Per-connection settings come from `TcpHostCall::Set`
(interfaces/streams/src/tcp.rs:143-172, applied by `Conn::apply_setting`, conn.rs:1280), and the spec
already reads them as user calls (`tcpSettingAsk`, RfcFormTcpReading.lean:181-199). The table is about
the defaults the spec takes from `EndpointConfig`.

| Field (literal) | Native source today | Other values runnable today? |
|---|---|---|
| `rto.alpha` 1/8, `rto.beta` 1/4 | hard-coded shifts in `rtt::Tcp::next` (base/core/src/rtt.rs:100-110: `(7*s + v) >> 3`, `(3*v + d) >> 2`; `next_wide` the same) | no |
| `rto.granularity` 1 | `rtt::TcpConfig.granularity` (base/core/src/rtt.rs:136); the layer always installs `TcpConfig::DEFAULT` (conn.rs:1203, 1205) or `TcpConfig::default()` at open (user.rs:250) | the type yes (`TcpConfig::new`, rtt.rs:160); the TCP layer no |
| `rto.initial` 1000 | `TcpConfig.initial_rto`, same sites | same |
| `rto.floor` 1000 | `TcpConfig.minimum`, same sites; `TcpConfig::new` refuses floor < 1000 (rtt.rs:168) | same |
| `rto.cap` some 60000 | `TcpConfig.maximum`, same sites; `limit_duration` also caps at `HORIZON = 2^64` (rtt.rs:10, 222) and `rto_ms` at `FAR` (conn.rs:1669-1671) | same |
| `r1`, `r1Syn` timeouts 3 | `R1_RETRANSMISSIONS = 3` (conn.rs:1096), read at output.rs:1760, 1778, arrive.rs:1930; `TcpSetting::R1Ms` is ignored (conn.rs:1287) | no |
| `r2` some (elapsed 180000) | default `Settings::DEFAULT.r2_ms = DEFAULT_R2_MS` (conn.rs:883, 1099); per connection `TcpSetting::R2Ms` (conn.rs:1429) | default no; per connection yes (already read as `setR2`) |
| `r2Syn` some (elapsed 180000) | `RetransLimits::DEFAULT.r2_syn_ms = MIN_R2_SYN_MS` (conn.rs:695, 1102), installed at user.rs:327, read at output.rs:1749, arrive.rs:1953; nothing else writes it | no |
| `keepIdle` 7200000 | no native counterpart: keep-alives are off by default (`keep_alive_ms = FAR`, conn.rs:885) and `TcpSetting::KeepAliveMs` always carries its interval (alive.rs:208). `KeepAliveOk` reads the interval only with keep-alives on (Endpoint.lean:4327-4329) | not observable |
| `keepAliveOctet` false | a keep-alive carries no octet (alive.rs:4-8, `idle_sent` alive.rs:250-) | no |
| `pushFlags` false | `TcpHostCall::Send` has no PUSH flag (interfaces/streams/src/tcp.rs:204-210) | no |
| `nagle` true | `Settings::DEFAULT.nagle = On` (conn.rs:882); per connection `TcpSetting::Nagle` | default no; per connection yes |
| `diffserv` 0 | `Settings::DEFAULT.tos = 0` (conn.rs:887); per connection `TcpSetting::Tos` | default no; per connection yes |
| `ttl` 64 | TCP sends `hop_limit: None` by default (`Settings::DEFAULT.hop_limit = None`, conn.rs:888); IP fills it from `ip::Config.hop_limit` (layers/ip/src/lib.rs:246, 1281-1283; `Config::new` sets 64, :268); per connection `TcpSetting::HopLimit` | yes: an IP configuration field |
| `reports` true | `Settings::DEFAULT.reports = On` (conn.rs:886); per connection `TcpSetting::Reports` | default no; per connection yes |
| `sendFraction` 1/2 | `sendable_unsent`: `2 * both >= max_window` (output.rs:133) | no |
| `receiveFraction` 1/2 | `update_step`: `min(capacity.div_ceil(2), send_mss)` (conn.rs:1686-1691) | no |
| `overrideMs` 200 | `SWS_OVERRIDE_MS = 1000` (output.rs:25); `persist_ms` = min(RTO, 1000) on a nonzero window (output.rs:1604-1611), which is 1000 since the RTO is at least the floor (at least 1000) | no. The literal 200 is not the native value |
| `probeBackoff` 2 | zero-window probes run on the RTO, doubled per expiry by `Estimator::expire` (base/core/src/rtt.rs:367-368) up to the cap; at the cap the factor is 1 | no |
| `challengeLimit` 100 | `Settings::DEFAULT.challenge_limit = DEFAULT_CHALLENGE_LIMIT` (conn.rs:893, 1104); per connection `ChallengeAckLimit` (conn.rs:1478) | default no; per connection yes |
| `challengeIntervalMs` 1000 | `Settings::DEFAULT.challenge_interval_ms = DEFAULT_CHALLENGE_INTERVAL_MS` (conn.rs:894, 774); per connection `ChallengeAckIntervalMs` (conn.rs:1488, 0 read as 1) | default no; per connection yes |

The batch's challenge pacing (5f25c22816, not on this branch: `owe_challenge_ack` first checks the row's
`invalid_ack_at` against `INVALID_RATELIMIT_MS` = 500) is stricter than the count limit, so the count
rule `ChallengeThrottleOk` stays true under it. The spec has no field for the pace; see section 2.

Read only by `Valid` and the Recommended form (not by `EndpointTrace`): `keepIdle` (Valid), `sendFraction`,
`receiveFraction`, `overrideMs` (Valid, `SenderSwsOk`, `ReceiverSwsOk`), `probeBackoff`
(`Recommended`, `ProbeTimingOk`), `keepAliveOctet` (`KeepAliveEmptyOk`). `EndpointTrace` reads `rto`,
`r1`, `r2`, `r1Syn`, `r2Syn`, `pushFlags`, `diffserv`, `ttl`, `reports`, `nagle`, `challengeLimit`,
`challengeIntervalMs` (Endpoint.lean:8270-8290 and the `*Now` readers, :1110-1398).

## 2. New statements

### 2.1 Which fields become native configuration

Native configuration (Rust change, failing-first test, then Aeneas regeneration):

- `rto.granularity`, `rto.initial`, `rto.floor`, `rto.cap`: the native type already has them
  (`TcpConfig`); only the TCP layer pins `DEFAULT`. Linux makes the floor and the ceiling configurable
  (route `rto_min`, `net.ipv4.tcp_rto_min_us`, `net.ipv4.tcp_rto_max_ms`).
- `r1` (and `r1Syn`, the same native count): Linux `net.ipv4.tcp_retries1`.
- `r2` default: Linux `net.ipv4.tcp_retries2`. Per connection it stays `TcpSetting::R2Ms`.
- `r2Syn`: Linux `net.ipv4.tcp_syn_retries`. The constructor refuses less than 180000 ms: that guard is
  MUST-23 itself (RFC 9293 3.8.3), so it is RFC behavior.
- `challengeLimit`, `challengeIntervalMs` defaults: RFC 5961 section 7 item 2, "The values for both the
  time and number of ACKs SHOULD be tunable by the system administrator". The batch's 500 ms pace
  (N6) becomes a field of the same struct when N6 lands, with its spec field and profile clause
  (deferred-work 0b), Linux `net.ipv4.tcp_invalid_ratelimit`. Until then the default limit and
  interval are what the spec reads.
- `ttl`: already native configuration (`ip::Config.hop_limit`). At the TCP boundary a default-hop-limit
  send is `hop_limit: None`, and the down relation leaves the TTL free for `None`
  (RfcFormTcpReading.lean:342, 357), so the TCP theorem holds for every `ttl`; the stack theorems
  instantiate it at the IP configuration's `hop_limit`.

Stated as fixed (no native field), with the reason:

- `rto.alpha` 1/8, `rto.beta` 1/4: RFC 6298 2.3 "SHOULD be computed using alpha=1/8 and beta=1/4";
  Linux `tcp_rtt_estimator` uses the same fixed shifts, with no knob.
- `keepIdle` 7200000: not observable natively (no call turns keep-alives on without an interval);
  MUST-28's two hours.
- `keepAliveOctet` false: MAY-6, not implemented; Linux sends no garbage octet.
- `pushFlags` false: MAY-15; the interface's SEND has no PUSH flag.
- `nagle` true: SHLD-7; Linux turns Nagle on with no default knob; MUST-17's per-connection switch is
  already a setting.
- `diffserv` 0: RFC 2474 4.1 default codepoint 000000; Linux has no default-TOS knob; per connection
  `Tos`.
- `reports` true: SHLD-20's switch is per connection (`Reports`); no default knob in Linux.
- `sendFraction` 1/2, `receiveFraction` 1/2: RFC 9293 3.8.6.2.1 / 3.8.6.2.2 recommended values, which
  the native code implements (output.rs:133, conn.rs:1688); Linux uses half the window too.
- `overrideMs` 1000 (not 200): the native override is `SWS_OVERRIDE_MS` (output.rs:25), within RFC 9293
  3.8.6.2.1's "0.1 - 1.0 seconds". `endpointConfigOf` states 1000, the native value.
- `probeBackoff` 2: SHLD-30. Read only by the Recommended form; see section 4 (cap).

### 2.2 Native shape

- New `pub struct TcpEndpoint` in interfaces/streams/src/tcp.rs, next to `TcpSetting`, so the RFC form
  in layers/*/verification/rfc-form (which imports `FictionetInterfaceStreams` and `FictionetCore`, not the
  TCP layer) can read it: `rto: fictionet_core::rtt::TcpConfig`, `r1_timeouts: u8`, `r2_ms: u64`,
  `r2_syn_ms: u64`, `challenge_limit: u32`, `challenge_interval_ms: u64`; `TcpEndpoint::DEFAULT` holds
  today's constants.
- `memory::Config` gains `endpoint: TcpEndpoint`. `Tcp` keeps it (new field `endpoint`); no step writes
  it after `Tcp::new`.
- `Tcp::new` returns `None` unless the endpoint is valid: the `TcpConfig::new` rules (granularity > 0,
  floor >= 1000, initial >= floor, cap >= 60000 and >= initial), `r2_syn_ms >= MIN_R2_SYN_MS`,
  `challenge_interval_ms >= 1`. The re-check is needed because the theorem quantifies over every Lean
  value of the translated struct, including ones a Rust caller cannot build through `TcpConfig::new`.
- The open paths install the host's values instead of the constants: `rtt_config` (user.rs:250),
  `reset_settings` (user.rs:321, 327: `r2_ms`, `challenge_limit`, `challenge_interval_ms`,
  `retrans.r2_syn_ms`), and a new per-row `retrans.r1_timeouts` read where `R1_RETRANSMISSIONS` is read
  today (output.rs:1760, 1778, arrive.rs:1930). `Conn::closed` / `reset_closed_in_place` keep the
  defaults: a closed row is reset again at open.
- Failing-first test (layers/tcp/tests/): a host built with a non-default endpoint (floor 3000, cap
  120000, R1 5, R2 300000, R2 SYN 240000, challenge 7 per 250 ms) shows each value on the wire or in the
  reports: first retransmission after 3000 ms, the R1 report after the fifth timeout, the SYN deleted at
  240 s, the eighth challenge ACK in 250 ms withheld; and `Tcp::new` refuses R2 SYN 179999. It fails
  today (the fields do not exist). Then regenerate the TCP translation.

### 2.3 Lean text

New small file layers/tcp/verification/rfc-form/RfcFormTcpEndpoint.lean (imported by RfcFormTcpReading):

```lean
/-- The RTO computation of a native `TcpConfig`. The native RTO never exceeds `2^64` ms
(`limit_duration`, base/core/src/rtt.rs:222), so an uncapped native config has that cap. -/
def rtoProfileOf (c : fictionet_core.rtt.TcpConfig) : RtoProfile where
  alpha := 1 / 8
  beta := 1 / 4
  granularity := c.granularity.val
  initial := c.initial_rto.val
  floor := c.minimum.val
  cap := some (match c.maximum with
    | none => 2 ^ 64
    | some m => min m.val (2 ^ 64))

/-- The spec's endpoint configuration of a native host: its `TcpEndpoint` and the
IP layer's default TTL. Fields with no native counterpart are fixed (design.md 2.1). -/
def endpointConfigOf (e : fictionet_interface_streams.tcp.TcpEndpoint) (ttl : Nat) :
    EndpointConfig where
  rto := rtoProfileOf e.rto
  r1 := .timeouts e.r1_timeouts.val
  r2 := if e.r2_ms.val = U64.max then none else some (.elapsed e.r2_ms.val)
  r1Syn := .timeouts e.r1_timeouts.val
  r2Syn := some (.elapsed e.r2_syn_ms.val)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := ttl
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 1000
  probeBackoff := 2
  challengeLimit := e.challenge_limit.val
  challengeIntervalMs := e.challenge_interval_ms.val

/-- The constructor's check makes the spec configuration valid. -/
theorem endpointConfigOf_valid {e : fictionet_interface_streams.tcp.TcpEndpoint}
    (ok : fictionet_layer_tcp.memory.endpoint_valid e = true) (ttl : Nat) :
    (endpointConfigOf e ttl).Valid
```

(`endpoint_valid` is the native check `Tcp::new` calls, translated; the theorem lives in the TCP
verification package if the rfc-form package cannot import the layer.)

RfcFormTcpReading.lean:

```lean
def tcpSettingAsk (ttl : Nat) : fictionet_interface_streams.tcp.TcpSetting → UserAsk
  ...
  | .HopLimit .Default => .setTtl ttl
  ...

def tcpReading (ttl : Nat) : Reading ... where ...   -- passes `ttl` to `tcpSettingAsk`

noncomputable def tcpHostForm (receiveBytes : Usize)
    (endpoint : fictionet_interface_streams.tcp.TcpEndpoint) (ttl : Nat)
    (key : Std.Array U8 32#usize) : Rfc ... :=
  form fictionet_interface_datagrams.IcmpMessage
    (tcpLocalConfigOf receiveBytes) key 0 (endpointConfigOf endpoint ttl)
```

`tcpEndpointConfig` is deleted (no compatibility alias).

The open-API theorem (TcpLayer/Top/Assembly/Discharges/TcpMeetsRfcDischarged.lean:239):

```lean
theorem tcp_meets_rfc_discharged
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : ...) (hRuns : ...) (hRows : ...) (hOwed : ...)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (ttl : Nat) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (rowEmitMinimal : RowEmitMinimalPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakes... mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } : Api ...)
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes config.endpoint ttl key)
        (TcpProtoSpec.HostCalls.tcpReading ttl)
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel
```

No validity premise: `start` gives the native check, and `endpointConfigOf_valid` gives `Valid`.
`tcp_meets_rfc` keeps its statement (it already takes any `cfg`).

Stack (net/verification/NetTop.lean:95, :134 and the same in NetTopCore.lean:1731, :1805,
StackHeadlineJoin.lean:402, :523, StackHeadlineJoinCore.lean:1270, :1290, :1400):

```lean
        (TcpProtoSpec.HostCalls.tcpHostForm tcfg.receive_bytes tcfg.endpoint ipHopLimit key)
        (TcpProtoSpec.HostCalls.tcpReading ipHopLimit)
```

where `ipHopLimit` is the `hop_limit.val` of the IP configuration the stack is built with. Not
checked yet: whether `NetOpenStackInit` builds IP with `Config::new` (64) or takes a configuration, and
whether the IP spec states that a `None` hop limit goes out as the configured one (that is what
pins the TCP spec's `ttl` at the stack level).

## 3. The mechanical rewrite

Measured on 0f5d678e29 (`git grep`, hand-written Lean):

- `tcpEndpointConfig`: 2,773 occurrences on 2,739 lines in 427 files (425 in layers/tcp/verification,
  plus RfcFormTcpReading.lean and rfc/tcp/TcpProtoSpec/R1R2TimeWaitWitnesses.lean).
- Field reads: `.rto` 444 lines (`rtoAfter` 276, `lastSend` 44, `rtoAtReaction` 22, the rest RTO
  lemmas taking the profile as an argument), `.r1` 10, `.timestampsForNew` 9, `.ttl` 8, `.rto.initial` 4,
  `.Valid` 3, `.rto.cap` 3, `.rto.bound` 2, `.pushFlags` 1. These lemmas are generic in the profile; the
  rewrite only renames.
- `RttProofs.config row.rtt_config` (already generic in the native config): 318 lines in 81 files; unchanged.

### 3.1 How the config variable is threaded

One explicit variable `ecfg : TcpProtoSpec.EndpointConfig`, chosen from Lean's elaboration data, not
from text:

1. Lean pass (read-only, over the built TCP verification environment): compute the set D of
   definitions, structures and abbrevs whose type or value mentions `tcpEndpointConfig` or a member of
   D (fixpoint), T1 the theorems whose statement mentions D or `tcpEndpointConfig`, and T2 the theorems
   that use them only in the proof. Collect, from each file's info trees, the source range of every
   use of a member of D. Write JSON.
2. Python pass, all 427 files at once:
   - replace `tcpEndpointConfig` by `ecfg`;
   - add `variable {ecfg : TcpProtoSpec.EndpointConfig}` after the file's `open` lines: every T1
     theorem then takes `ecfg` implicitly, found by unification from its hypotheses, so the positional
     uses of theorems do not change;
   - give each member of D an explicit first binder `(ecfg : TcpProtoSpec.EndpointConfig)` (a Prop
     structure like `RowMatchesInc` or `RowsInv` cannot infer an implicit config), and insert `ecfg`
     after the head at every use range of a member of D from step 1. Projections and anonymous
     constructors take structure parameters implicitly, so they do not change.
3. One build of the edited modules; hand-fix the failures.

At the top, `ecfg := endpointConfigOf config.endpoint ttl`. One host-level clause ties it to the state:
`RowsInv` (which already takes `config`) gains `ecfg_agrees : ecfg = endpointConfigOf s.endpoint ttl`
and `endpoint_valid`. No native step writes `Tcp.endpoint`, so the clause is kept by the host-level
RowsInv frame (deferred-work 2b names that frame as missing; write it first, before the clause).

### 3.2 Lemmas that use concrete values and need hypotheses instead

T2 (proof-only users) are the concrete-value lemmas; step 1 lists them by name. Static counts now:

- The literal unfolded in a tactic (`simp`/`dsimp`/`norm_num [tcpEndpointConfig]`): 18 lines in 12 files
  (TcpLayerTopCloseArriveReopen 1820, HandshakeArriveListenSynRowMatch 832, HandshakeOpenFreshActive 384,
  443, HandshakeOpenFreshPassive 269, 297, HandshakeStatusSetSet 250, RowsInvPlusHostFreshPassive 269, 297,
  RowsInvPlusHostSet 313, StreamR2 55, TimersRowEmitResidualMinimalDefs 351, TimersRtoRfc 755, 762, 764,
  TimersTickDeferredReceiptStall 487, 494, 497). Each reads one field; it gets the field from
  `ecfg_agrees` (for example `ecfg.r2Syn = some (.elapsed row.retrans.r2_syn_ms.val)`).
- `have hcap : tcpEndpointConfig.rto.cap = some 60000 := rfl`: 3 lines.
- The native RTO config pinned as a record (`initial_rto := 1000#u64 ... maximum := some 60000#u64`):
  77 lines in 45 files. Becomes `rtoProfileOf row.rtt_config = ecfg.rto` (row clause
  `rtt_min_floor`, TcpLayer/Inv/TopInv/OfFrame.lean:722, and `SavedRestoreWf.rtt_config`, :3861).
- RTO bounds `1000 ≤ rto` / `rto ≤ 60000` and `min 60000 (2 * rto)`: `60000` is on 232 lines in 73 files,
  155 of them outside the record. Become `ecfg.rto.floor ≤ rto ≤ capOf ecfg.rto`
  (`ConnectedRttBounds.rto_min/rto_max`, :4413-4414).
- `r2_syn_ms = 180000#u64` and `retry_since + 180000 ≤ now`: `180000` on 100 lines in 37 files
  (`r2_syn_ms` on 186 lines in 76 files). Becomes `ecfg.r2Syn = some (.elapsed row.retrans.r2_syn_ms.val)`
  (`RowsInv.retrans_limits_wf`, `SavedRestoreWf.r2_syn_ms`) and `retry_since + r2_syn_ms ≤ now`.
- Native constants read by name: `R1_RETRANSMISSIONS` 100 lines / 27 files (becomes the row's
  `retrans.r1_timeouts`, with `ecfg.r1 = .timeouts row.retrans.r1_timeouts.val`), `MIN_R2_SYN_MS` 14 / 12,
  `DEFAULT_R2_MS` 10 / 8, `DEFAULT_CHALLENGE_LIMIT` 10 / 8, `DEFAULT_CHALLENGE_INTERVAL_MS` 9 / 7,
  `TcpConfig.DEFAULT` 6 / 4. These are the open-path proofs (fresh active / passive, reset settings):
  they read `s.endpoint` instead.
- `1000` is on 587 lines in 125 files, mixed (RTO floor, initial RTO and unrelated milliseconds);
  T2 and the rto-bound pattern above separate them, not a text count.

Hypotheses come from the two clauses above and from `endpointConfigOf_valid`; none is a premise of
the top theorem.

## 4. Order of work and what stays open

1. Check before proving: a native run (test harness) with the non-default endpoint of 2.2 and with
   `maximum: None` and a large initial RTO, checked against the spec at `endpointConfigOf`. In
   particular whether the RTO near `2^64` (the native `HORIZON` cap and `rto_ms` clamp to `FAR`, where
   `now.saturating_add(rto)` gives a timer that never fires) keeps `rto_sync` and the timing clauses
   true. If it does not, the run decides the fix (a native bound, or a different `rtoProfileOf`
   cap), posted with the run.
2. Native change (2.2) with its failing-first test; regenerate the TCP translation; build the
   translation package.
3. Spec side: RfcFormTcpEndpoint.lean, `tcpSettingAsk ttl` / `tcpReading ttl` / `tcpHostForm`; delete
   `tcpEndpointConfig`. Translate the RFC witness file that names it.
4. Frames first: the host-level RowsInv frame (keeps `Tcp.endpoint`), then the `ecfg_agrees` and
   `endpoint_valid` clauses through it; turn the row pins (`rtt_min_floor`, `retrans_limits_wf`,
   `SavedRestoreWf`) into agreement clauses through the existing slot frame (`SClause`).
5. The Lean data pass and the one Python pass (3.1), one build of the edited modules, hand fixes.
6. The concrete-value lemmas (3.2) from the agreement clauses.
7. Restate `tcp_meets_rfc_discharged`, NetTop, NetTopCore, StackHeadlineJoin(Core); one closure check.

Stays open:

- `RowEmitMinimalPlusResidual` stays a premise of `tcp_meets_rfc_discharged`, as now.
- `tcpLocalConfigOf` keeps its literals (`initialPathLimit` 1480, `initialIpv6PathLimit` 1240, `mmsR`
  1480, `isnClock` 250 per ms, the RFC 5961 / 6191 switches). They follow native constants (`MSS_V4`,
  conn.rs:1107) and are the "configuration lifts" item of deferred-work step 5, not this design.
- The challenge pace (N6, 500 ms) gets its field and profile clause when the batch lands it.
- The Recommended form is not part of the top theorem. With `probeBackoff` 2, `ProbeTimingOk` is false
  once the RTO reaches the cap (the probe interval stops doubling); that is a Recommended-form question.
- Section 2.3's stack-level TTL agreement depends on checks not yet made (`NetOpenStackInit`'s IP
  configuration; the IP spec's default hop limit).
- Not measured: the callers of `reset_settings` and `start_sending` that will pass the endpoint, the
  sizes of D, T1 and T2 (step 1 output), and the TCP proof tree's failure count after the pass.
