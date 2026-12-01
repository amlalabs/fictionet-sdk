import RfcFormTcpHost
import RfcFormTcpUniq

/-! # TCP `rfc-form` Positive & Negative Witnesses (`R3-C9`, `R3-m5`, `M3`, `M6`, `m1`, `m9`)

Self-contained positive and negative witnesses exercising the whole-host and
cross-incarnation TCP specification obligations in `RfcFormTcp` and
`RfcFormTcpHost`:

1. `R3-C9` + `m1` (`HostForm.HostRules` 4-tuple uniqueness across distinct live
   connection records, including `.openActive` collision checks even when
   `x.pair = none`):
   - Positive: two distinct live records (`nm = 1`, `nm = 2`) owning different
     4-tuples (`p1 ≠ p2`), each starting with a genuine `.openActive` and valid
     wire `<SYN>`, satisfy FULL `(HostForm.form ...).Allowed` (both `RecReads`
     with full `EndpointTrace` and `HostRules`).
   - Negative (1): two distinct live records (`nm = 1 ≠ nm = 2`) opening and
     sending `<SYN>` for the same 4-tuple `p1` fail `(HostForm.form ...).Allowed`
     (for ALL `cs`).
   - Negative (2): record `nm = 2` issuing `.openActive` for `p1` (with
     `x.pair = some p1`) while `nm = 1` holds a live TCB for `p1` fails
     `(HostForm.form ...).Allowed` (for ALL `cs`).
   - Negative (3, `m1`): record `nm = 2` issuing `.openActive` for `p1` with
     `x.pair = none` while `nm = 1` holds a live TCB for `p1` STILL fails both
     `HostRules` and `(HostForm.form ...).Allowed` (for ALL `cs`).

2. `R3-m5` (`m9` upgraded: genuine two-incarnation logs where incarnation 1
   validly ends via passive OPEN + CLOSE + `.userClose`, and `localAddress`
   consistency on `.closed` / `.discarded`):
   - Positive (1): genuine 2-incarnation log with non-decreasing timestamps
     (`t = 100` then `t = 150`) satisfies FULL `(TcpProtoSpec.form ...).Allowed`.
   - Negative (1): genuine 2-incarnation log with decreasing timestamps
     (`t = 100` then `t = 50`) satisfies ALL 7 non-timestamp clauses of `Reads`
     (including `Linked`, `Reopens`, last-log clause, `Ev.Ok`, and full
     `EndpointTrace` for BOTH incarnations), and fails ONLY `Pairwise`, hence
     `¬ (TcpProtoSpec.form ...).Allowed` (for ALL `cs`) and
     `¬ (HostForm.form ...).Allowed` (for ALL `cs`).
   - Positive & Negative (2): `.closed` and `.discarded` host events with
     matching vs mismatched `localAddress` (`a.s.ip.localAddress = a.destination`
     and `s.ip.localAddress = dst`).

3. `M6` (RFC 9293 §3.9.2.2 MUST-54 ICMP demultiplexing in `HostForm.EvOk`):
   - Positive: an IPv4 ICMP error quoting `p1`'s IP addresses and TCP ports
     (`protocol = 6`) delivered to live TCB `p1` satisfies `HostForm.EvOk`.
   - Negatives: wrong quoted TCP ports (`p2` delivered to `p1`, both with
     `x.pair = some p1` and `x.pair = none`), wrong quoted IP addresses, wrong
     protocol (`17`), and delivery to a record without a live TCB all violate
     `HostForm.EvOk`.

4. `M3` (RFC 9293 §3.10.7.1 / §3.6.1 MAY-2 `(c.start == .reopened)` wiring in
   `RfcFormTcp.Reads` and `HostForm.Inc.Ok`):
   - Negative: a fresh log `[.entry (.received peerSyn recvMore1)]` with no
     `OPEN` is rejected by `(TcpProtoSpec.form ...).Allowed` for EVERY `cs` and
     EVERY configuration.
   - Positive: a `.reopened` incarnation (`c.start == .reopened = true`) passes
     `SynRequiresOpenOk`, `connectionLive = true`, and `UserCallsStateOk` for a
     subsequent `SEND`, whereas a `.fresh` incarnation fails all three.
-/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## Concrete test fixtures -/

private def addr1 : AddressesRoutes.Address := .v4 0x0a000001#32
private def addr2 : AddressesRoutes.Address := .v4 0x0a000002#32

private theorem addr1_ne_addr2 : addr1 ≠ addr2 := by decide

private def p1 : Pair AddressesRoutes.Address :=
  ⟨⟨addr1, 12345⟩, ⟨addr2, 80⟩⟩

private def p2 : Pair AddressesRoutes.Address :=
  ⟨⟨addr1, 12346⟩, ⟨addr2, 80⟩⟩

private theorem p1_ne_p2 : p1 ≠ p2 := by decide

private def net12 : Network := exNet

private theorem network_p1 : network p1 = some net12 := rfl
private theorem network_p2 : network p2 = some net12 := rfl

private def rtoStd : RtoProfile :=
  { alpha := 1 / 8, beta := 1 / 4, granularity := 1, initial := 1000, floor := 1000, cap := none }

private def ecfg : EndpointConfig where
  rto := rtoStd
  r1 := .count 3
  r2 := some (.elapsed 100000)
  r1Syn := .count 3
  r2Syn := some (.elapsed 180000)
  keepIdle := 2 * 60 * 60 * 1000
  keepAliveOctet := false
  pushFlags := false
  nagle := true
  diffserv := 0
  ttl := 64
  reports := true
  sendFraction := 1 / 2
  receiveFraction := 1 / 2
  overrideMs := 200
  probeBackoff := 2
  challengeLimit := 100
  challengeIntervalMs := 1000

private theorem ecfg_valid : ecfg.Valid := by
  unfold EndpointConfig.Valid ecfg rtoStd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro _ h; cases h
  · intro n h; cases h; decide
  · intro n h; cases h; decide
  · intro r2 h; cases h; trivial
  · intro r2 h; cases h; trivial
  · intro ms h; cases h; decide
  · intro n h; cases h
  · decide
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def sendMore1 : SendMore :=
  { diffserv := 0, ttl := 64, sourceRoute := none,
    localAddress := addr1 }

private def recvMore1 : RecvMore :=
  { localAddress := addr1, ipOptions := [] }

/-- Valid wire `<SYN>` for `p1` (`12345 → 80`, `t = 1`), reusing `exWireSend`. -/
private def syn1Tx : Tx := exWireSend

/-- Valid wire `<SYN>` for `p1` at `t = 2` (same bytes/segment, timestamp `2`). -/
private def syn1At2Tx : Tx := { exWireSend with t := 2 }

/-- 20-byte IPv4 `<SYN>` for `p2` (`12346 → 80`, `seq = 1250`, the ISN clock at 2 ms (MUST-8), `window = 64240`)
with valid checksum over `net12`. -/
private def syn2Raw : Bytes :=
  beBytes 2 12346 ++ beBytes 2 80 ++ beBytes 4 1250 ++ beBytes 4 0 ++
    [0x50, 0x02] ++ beBytes 2 64240 ++ [0x00, 0x00, 0x00, 0x00]

private def syn2Cksum : Nat := computedChecksum net12 syn2Raw

private def syn2Bytes : Bytes :=
  (syn2Raw.set 16 (UInt8.ofNat (syn2Cksum / 256))).set 17 (UInt8.ofNat (syn2Cksum % 256))

private def syn2Seg : Segment :=
  { header := parseHeader syn2Bytes, options := [], data := [] }

private def syn2Tx : Tx :=
  { t := 2
    bytes := syn2Bytes
    seg := syn2Seg
    ect := false
    dontFragment := true
    pathProbeLimit := none
    loc := { rcvWnd := 64240, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

private def evOpenActive (p : Pair AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨some p, some (.active p.localSocket.port p.remoteSocket),
    .entry (.user t (.openActive (some p.localSocket.address) false none))⟩

/-- Active OPEN tagged with `pair := none` (specifically exercising `m1`). -/
private def evOpenActiveNone (p : Pair AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨none, some (.active p.localSocket.port p.remoteSocket),
    .entry (.user t (.openActive (some p.localSocket.address) false none))⟩

private def evSyn1 : Tagged Unit :=
  ⟨some p1, none, .entry (.sent syn1Tx sendMore1)⟩

private def evSyn1At2 : Tagged Unit :=
  ⟨some p1, none, .entry (.sent syn1At2Tx sendMore1)⟩

private def evSyn2 : Tagged Unit :=
  ⟨some p2, none, .entry (.sent syn2Tx sendMore1)⟩

private def evOpenPassive (t : Nat) : Ev Unit :=
  .entry (.user t (.openPassive (some addr1)))

private def passiveClosedEvs (t : Nat) : List (Ev Unit) :=
  [ .entry (.user t (.openPassive (some addr1)))
  , .entry (.user t .close)
  , .entry (.wire (.closed t .userClose)) ]

/-! ## Reusable `ValidTrace` and `EndpointTrace` proofs -/

private def res {ε α : Type} : Except ε α → Sum ε α
  | .error e => .inl e
  | .ok a => .inr a

private theorem ended_nil : ended ([] : List Event) = false := rfl
private theorem phase_nil (a : Agreed) : phase a [] = .start := rfl
private theorem sndState_nil (a : Agreed) : sndState a [] = SndState.init := rfl

private theorem syn2_validTrace :
    ValidTrace exWireCfgOf 0 net12 0 exWireAgreed [.sent syn2Tx] := by
  have hencode : Encodes net12 syn2Tx.seg syn2Tx.bytes := by
    unfold Encodes
    refine ⟨?_, by decide +kernel, by decide +kernel⟩
    have h : res (decode net12 syn2Tx.bytes) = Sum.inr syn2Tx.seg := by decide +kernel
    cases hd : decode net12 syn2Tx.bytes with
    | error _ => simp [hd, res] at h
    | ok seg =>
      simp [hd, res] at h
      exact congrArg Except.ok h
  have hsend : SendOk net12 exWireConfig exWireAgreed [] syn2Tx := by
    unfold SendOk
    refine ⟨hencode, ?_⟩
    simp [SendRules, SendSequenceOk, DataWindowOk, OfferedEdgeOk, maxOfferedEdge,
      keepAliveForm,
      PathMtuSendOk, SegmentSizeOk, effSndMss, sendMssNow, mmsSFor, pathLimit,
      owedReplies, withPrefix, withPrefixAux, sndState, SndState.init,
      sentOctets, ourFinSeq, phase, established, peerSyn, txs, rxs,
      Event.tx?, Event.rx?, ourSyns, tsOkNow, handshakeSeen, peerSyns,
      tsState, synced, isProbe, effectiveWindow, peerAckWindow, ectEver, cwrPending,
      syn2Tx, syn2Seg, syn2Bytes, syn2Raw, syn2Cksum, exWireConfig, exWireAgreed, net12, exNet,
      Network.version, defaultSendMss, maxSegmentLen, Segment.isSyn,
      Segment.isInitialSyn, Segment.isSynAck, Segment.mssValues,
      Segment.wsValues, Segment.tsValues, Segment.sackValues,
      Segment.hasSackPermitted, Segment.isEcnSetupSynAck,
      LocalConfig.tsValue, maxShift, Flags.ofNat, Nat.testBit, parseHeader, byteAt, be16At, be32At,
      beBytes, computedChecksum, inRange32]
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by simp [ConnectionPortsOk], by decide, by decide, by simp [exWireConfig],
    by decide, by decide, trivial, ?_, ?_, ?_, ?_, ?_⟩
  · intro hts
    simp [exWireAgreed] at hts
  · intro _
    exact ⟨isnClockOk_exact _, exWireKeyed⟩
  · intro i _ _ _ hi
    cases i <;> simp at hi
  · refine ⟨fun n => by
      rcases n with _ | n
      · simp [acksSpent, withPrefix, withPrefixAux]
      · simp only [List.take_succ_cons, List.take_nil]
        decide +kernel,
      fun pe hp => by
        simp [withPrefix, withPrefixAux] at hp
        subst pe
        decide +kernel⟩
  · intro pe hp
    simp [withPrefix, withPrefixAux] at hp
    subst pe
    simp [EventOk, AgreedOk, peerSyn, handshakeSeen, rxs, Event.rx?,
      ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx,
      pendingAbort, lastAck, timeWait, ourFinSeq, txs, activeClose]
    exact hsend

private theorem validTrace_nil :
    ValidTrace exWireCfgOf 0 net12 0 exWireAgreed [] := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by simp [ConnectionPortsOk], by decide, by decide, by simp [exWireConfig],
    by decide, by decide, trivial,
    fun h => by simp [exWireAgreed] at h,
    fun h => by simp [ourSyns, txs] at h,
    fun i _ _ _ hi => by simp at hi,
    ⟨fun n => by cases n <;> simp [acksSpent, withPrefix, withPrefixAux],
     fun _ hp => by simp [withPrefix, withPrefixAux] at hp⟩,
    fun _ hp => by simp [withPrefix, withPrefixAux] at hp⟩

private theorem validTrace_userClose (t : Nat) :
    ValidTrace exWireCfgOf 0 net12 0 exWireAgreed [.closed t .userClose] := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by simp [ConnectionPortsOk], by decide, by decide, by simp [exWireConfig],
    by decide, by decide, trivial,
    fun h => by simp [exWireAgreed] at h,
    fun h => by simp [ourSyns, txs, Event.tx?] at h,
    fun i _ _ _ hi => by cases i <;> simp at hi,
    ⟨fun n => by cases n <;> simp [acksSpent, withPrefix, withPrefixAux],
     fun pe hp => by simp [withPrefix, withPrefixAux] at hp; subst pe; simp⟩,
    fun pe hp => by
      simp [withPrefix, withPrefixAux] at hp
      subst pe
      simp [EventOk, AgreedOk, peerSyn, handshakeSeen, rxs, Event.rx?,
        ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx,
        pendingAbort, lastAck, timeWait, ourFinSeq, txs, activeClose, CloseOk, phase,
        established, sndState, SndState.init, ourSyns]⟩

private theorem validTrace_closeReq_userClose (t : Nat) :
    ValidTrace exWireCfgOf 0 net12 0 exWireAgreed [.closeRequested t, .closed t .userClose] := by
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by simp [ConnectionPortsOk], by decide, by decide, by simp [exWireConfig],
    by decide, by decide, ⟨Nat.le_refl t, trivial⟩,
    fun h => by simp [exWireAgreed] at h,
    fun h => by simp [ourSyns, txs, Event.tx?] at h,
    fun i _ _ _ hi => by match i with | 0 | 1 | i + 2 => simp at hi,
    ⟨fun n => by match n with
       | 0 | 1 | n + 2 => simp [acksSpent, withPrefix, withPrefixAux],
     fun pe hp => by
       simp [withPrefix, withPrefixAux] at hp
       rcases hp with rfl | rfl <;> simp⟩,
    fun pe hp => by
      simp [withPrefix, withPrefixAux] at hp
      have hpf : peerFinSeq exWireAgreed [] = none := rfl
      have hpf1 : peerFinSeq exWireAgreed [.closeRequested t] = none := rfl
      have hfa1 : ourFinAcked exWireAgreed [.closeRequested t] = false := rfl
      have htx1 : (Event.closeRequested t).tx? = none := rfl
      rcases hp with rfl | rfl
      · simp [EventOk, AgreedOk, peerSyn, handshakeSeen, rxs, Event.rx?,
          ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx,
          pendingAbort, lastAck, timeWait, ourFinSeq, txs, activeClose, hpf]
      · simp [EventOk, AgreedOk, peerSyn, handshakeSeen, rxs, Event.rx?,
          ended, withPrefix, withPrefixAux, awaitingRstClose, lastRxTx,
          pendingAbort, lastAck, timeWait, ourFinSeq, txs, activeClose, CloseOk, phase,
          established, sndState, SndState.init, ourSyns, hpf, hpf1, hfa1, htx1]⟩

set_option synthInstance.maxSize 512 in
/-- Full `EndpointTrace` proof for a 2-entry active-open + `<SYN>` log
`[.user tOpen (.openActive (some addr1) false none), .sent tx sendMore1]`. -/
private theorem endpointTrace_openActive_syn (tOpen : Nat) (tx : Tx)
    (hle : tOpen ≤ tx.t)
    (hvt : ValidTrace exWireCfgOf 0 net12 0 exWireAgreed [.sent tx])
    (hsyn : tx.seg.header.flags.syn = true)
    (hack : tx.seg.header.flags.ack = false)
    (hfin : tx.seg.header.flags.fin = false)
    (hdata : tx.seg.data = [])
    (hisn : IsnFormulaOk net12 exWireConfig exWireAgreed [] tx) :
    EndpointTrace exWireCfgOf 0 net12 0 ecfg exWireAgreed
      ([.user tOpen (.openActive (some addr1) false none), .sent tx sendMore1] : List (Entry Unit)) false := by
  let tr : List (Entry Unit) :=
    [.user tOpen (.openActive (some addr1) false none), .sent tx sendMore1]
  have hproj : proj tr = [.sent tx] := rfl
  have hpref : prefixes tr =
      [ ([], .user tOpen (.openActive (some addr1) false none))
      , ([.user tOpen (.openActive (some addr1) false none)], .sent tx sendMore1) ] := rfl
  show EndpointTrace exWireCfgOf 0 net12 0 ecfg exWireAgreed tr false
  unfold EndpointTrace
  refine ⟨?_, ?_, ecfg_valid, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ShapeOk
    intro e he
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> trivial
  · -- EntryTimesOk
    intro i j hij x y hx hy
    match i, j with
    | 0, 1 =>
      simp only [tr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
      subst hx; subst hy; exact hle
    | 0, j + 2 | 1, j + 2 | i + 2, _ => simp [tr] at hx hy
    | 1, 0 | 0, 0 | 1, 1 => omega
  · rw [hproj]; exact hvt
  · -- RttClearOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  · -- RetransmitTimingOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro _ y hret
      have hp0 : proj ([.user tOpen (.openActive (some addr1) false none)] : List (Entry Unit)) = [] := rfl
      simp [retransmits, outstanding, hp0, sndState_nil, SndState.init] at hret
  · -- TimeoutResendOk
    intro i _ _ _ hi
    match i with
    | 0 | 1 | i + 2 => simp [tr] at hi
  · -- RttSamplesOk
    intro k _ _ hk
    match k with
    | 0 | 1 | k + 2 => simp [tr] at hk
  · -- RttPerRttOk
    intro _ j _ _ _ _ _ _ _ hj
    match j with
    | 0 | 1 | j + 2 => simp [tr] at hj
  · -- R1Ok
    intro i j _ _ _ _ _ hij hi hj
    match i, j with
    | 0, _ | _, 0 | i + 2, _ | _, j + 2 => simp [tr] at hi hj
    | 1, 1 => omega
  · -- R2Ok
    refine ⟨?_, ?_⟩
    · intro j _ _ hj _ _ _ hout
      match j with
      | 0 | j + 2 => simp [tr] at hj
      | 1 =>
        have hp0 : proj (tr.take 1) = [] := rfl
        simp [hp0, sndState_nil, SndState.init, outstanding] at hout
    · intro i _ hi
      match i with
      | 0 | 1 | i + 2 => simp [tr] at hi
  · -- TimeoutCloseOk
    intro i _ _ _ hi
    match i with
    | 0 | 1 | i + 2 => simp [tr] at hi
  · -- KeepAliveOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro hka
      have hp0 : proj ([.user tOpen (.openActive (some addr1) false none)] : List (Entry Unit)) = [] := rfl
      simp [keepAliveForm, hp0, sndState_nil, SndState.init] at hka
  · -- CongestionRecordsOk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro pe hp; rw [hpref] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> trivial
    · intro i _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
    · intro i _ _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
    · intro i _ _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
  · -- CaPerRttOk
    intro _ j _ _ _ _ _ _ hj
    match j with | 0 | 1 | j + 2 => simp [tr] at hj
  · -- CwndBoundOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro _ hne; exact absurd hdata hne
  · -- EceTimerOk
    refine ⟨fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩
  · -- EcnResponseOk
    intro i _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
  · -- CwndReducedOk
    refine ⟨fun i _ _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩
  · -- CloseReportOk
    intro i _
    refine ⟨fun _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩
  · -- UrgentReportOk
    intro i _ _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
  · -- SendUrgentOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro _ hsynF; rw [hsyn] at hsynF; cases hsynF
  · -- WindowUpdateBackedOk
    intro i x m hi
    match i with
    | 0 | i + 2 => simp [tr] at hi
    | 1 =>
      simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Entry.sent.injEq] at hi
      rcases hi with ⟨rfl, rfl⟩
      intro _ hbare
      unfold bareAck at hbare
      rw [hack] at hbare
      cases hbare
  · -- UserCallsStateOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inl (by simp [connectionLive, proj, ended_nil])
    · trivial
  · -- OpenOk
    refine ⟨?_, ?_⟩
    · intro i t c hi
      match i with
      | 0 =>
        simp only [tr, List.getElem?_cons_zero, Option.some.injEq, Entry.user.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · intro l hl
          rcases hl with ⟨_, _, h⟩ | h
          · cases h
            refine ⟨rfl, ?_, ?_⟩
            · intro x m hm
              simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h1 | h2
              · cases h1
              · cases h2; rfl
            · intro _ _ hm
              simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with h | h <;> cases h
          · cases h
        · intro _ _ h; cases h
        · intro l b r h; cases h; exact ⟨rfl, by decide⟩
      | 1 | i + 2 => simp [tr] at hi
    · intro i _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
  · -- PushOk
    intro _ pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro hnew
      simp [newOctets, hdata] at hnew
  · -- IcmpOk
    refine ⟨⟨fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩,
            fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩
  · -- IpFieldsOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · refine ⟨rfl, ?_⟩
      simp [userRoute, lastCall, openedPassively]
  · -- LossRecoveryOk
    refine ⟨fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            rfl,
            fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ _ _ _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ _ _ _ hi _ he _ => by match i with | 0 | i + 2 => simp [tr] at hi | 1 => cases he⟩
  · -- LocalAddressOk
    intro i j _ _ hij hj
    match i, j with
    | 0, 1 =>
      refine ⟨fun _ _ hi => by simp [tr] at hi, fun _ _ hi => by simp [tr] at hi⟩
    | _, 0 | _, j + 2 => simp [tr] at hj
    | 1, 1 | i + 2, 1 => omega
  · -- ReturnRouteFromOptionOk
    intro _ _ hm
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> cases h
  · -- SendDataOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro _ i hi; simp [hdata] at hi
  · -- SendAfterCloseOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  · -- FinAfterCloseOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro hf; rw [hfin] at hf; cases hf
  · -- AbortCallOk
    intro pe hp hab; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [Entry.abortCall] at hab
  · -- ReceiveDataOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  · -- AbortCloseOk
    intro i _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
  · -- RefusedOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  · -- CloseCallOk
    refine ⟨fun i _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩
  · -- LossDetectedOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> trivial
  · -- SynRequiresOpenOk
    intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · intro _; rfl
  · -- UserTimeoutOk
    refine ⟨fun i _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩
  · -- ReportSoundOk
    intro i _ _ hi; match i with | 0 | 1 | i + 2 => simp [tr] at hi
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun j x m hj hsa => ?_, fun i _ _ hi => by
        match i with | 0 | 1 | i + 2 => simp [tr] at hi⟩
      match j with
      | 0 => simp [tr] at hj
      | 1 =>
        simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.sent.injEq] at hj
        obtain ⟨rfl, -⟩ := hj
        simp [Segment.isSynAck, hack] at hsa
      | j + 2 => simp [tr] at hj
    · exact fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi
    · intro _ pe hp
      rw [hpref] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · trivial
      · rw [exWireCfgOf_zero]; exact hisn

/-- Full `EndpointTrace` proof for a validly ended passive-open + close + `.userClose`
incarnation `[.user t (.openPassive (some addr1)), .user t .close, .wire (.closed t .userClose)]`. -/
private theorem endpointTrace_passive_closed (t : Nat) :
    EndpointTrace exWireCfgOf 0 net12 0 ecfg exWireAgreed
      (entries (passiveClosedEvs t)) false := by
  let tr : List (Entry Unit) :=
    [.user t (.openPassive (some addr1)), .user t .close, .wire (.closed t .userClose)]
  have hproj : proj tr = [.closeRequested t, .closed t .userClose] := rfl
  have hpref : prefixes tr =
      [ ([], .user t (.openPassive (some addr1)))
      , ([.user t (.openPassive (some addr1))], .user t .close)
      , ([.user t (.openPassive (some addr1)), .user t .close], .wire (.closed t .userClose)) ] := rfl
  show EndpointTrace exWireCfgOf 0 net12 0 ecfg exWireAgreed tr false
  unfold EndpointTrace
  refine ⟨?_, ?_, ecfg_valid, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> trivial
  · intro i j hij x y hx hy
    match i, j with
    | 0, 1 | 0, 2 | 1, 2 =>
      simp only [tr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx hy
      subst hx; subst hy; exact Nat.le_refl t
    | i + 3, _ | _, j + 3 => simp [tr] at hx hy
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => omega
  · rw [hproj]; exact validTrace_closeReq_userClose t
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro i _ _ _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · intro k _ _ hk; match k with | 0 | 1 | 2 | k + 3 => simp [tr] at hk
  · intro _ j _ _ _ _ _ _ _ hj; match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj
  · intro i _ _ _ _ _ _ _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · refine ⟨fun j _ _ hj => by match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj,
            fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · intro i _ c hc hi; rcases hc with rfl | rfl <;> (match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi)
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · refine ⟨fun pe hp => by
      rw [hpref] at hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> trivial,
      fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
      fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
      fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · intro _ j _ _ _ _ _ _ hj; match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · refine ⟨fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · intro i _ _ _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · refine ⟨fun i _ _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · intro i _
    refine ⟨fun _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun _ c hi hc => by
              match i with
              | 0 | 1 | i + 3 => simp [tr] at hi
              | 2 =>
                simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq, Entry.wire.injEq, Event.closed.injEq] at hi
                rcases hi with ⟨-, rfl⟩
                rcases hc with h | h <;> cases h⟩
  · intro i _ _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro i _ _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simp [connectionLive, proj, ended_nil]
    · have hp0 : proj ([.user t (.openPassive (some addr1))] : List (Entry Unit)) = [] := rfl
      simp [connectionLive, Entry.openCall, hp0, ended_nil, Entry.closeCall]
    · trivial
  · refine ⟨?_, fun i _ _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
    intro i _ c hi
    match i with
    | 0 =>
      simp only [tr, List.getElem?_cons_zero, Option.some.injEq, Entry.user.injEq] at hi
      rcases hi with ⟨-, rfl⟩
      refine ⟨?_, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      intro l hl
      rcases hl with ⟨_, _, h⟩ | h
      · cases h
      · cases h
        refine ⟨rfl, fun _ _ hm => ?_, fun _ _ hm => ?_⟩ <;>
        · simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h <;> cases h
    | 1 =>
      simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Entry.user.injEq] at hi
      rcases hi with ⟨-, rfl⟩
      refine ⟨(fun _ hl => by rcases hl with ⟨_, _, h⟩ | h <;> cases h),
              (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    | 2 | i + 3 => simp [tr] at hi
  · intro _ pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · refine ⟨⟨fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩,
            fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · refine ⟨fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            rfl,
            fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ _ _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · intro _ j _ _ _ hj; match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj
  · intro _ _ hm
    simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> cases h
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro pe hp hab; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [Entry.abortCall] at hab
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro i _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · -- CloseCallOk
    refine ⟨?_, ?_⟩
    · intro i _ hi
      match i with
      | 0 | 1 | i + 3 => simp [tr] at hi
      | 2 =>
        have hlive : connectionLive exWireAgreed (tr.take 1) false = true := rfl
        exact ⟨1, t, rfl, rfl, hlive⟩
    · intro i _ hi _ _
      match i with
      | 0 | 2 | i + 3 => simp [tr] at hi
      | 1 =>
        refine ⟨fun _ => ⟨2, t, inResponse_next tr 1, rfl⟩, fun hq => ?_⟩
        simp [tr, queued, written, sendStream] at hq
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro pe hp; rw [hpref] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> trivial
  · refine ⟨fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · intro i _ _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun j _ _ hj => by match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj,
        fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
    · exact fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
    · intro _ pe hp
      rw [hpref] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> trivial

/-- Full `EndpointTrace` proof for a 1-entry passive-open incarnation
`[.user t (.openPassive (some addr1))]`. -/
private theorem endpointTrace_passive_only (t : Nat) :
    EndpointTrace exWireCfgOf 0 net12 0 ecfg exWireAgreed
      (entries [evOpenPassive t]) false := by
  let tr : List (Entry Unit) := [.user t (.openPassive (some addr1))]
  have hproj : proj tr = [] := rfl
  have hpref : prefixes tr = [([], .user t (.openPassive (some addr1)))] := rfl
  show EndpointTrace exWireCfgOf 0 net12 0 ecfg exWireAgreed tr false
  unfold EndpointTrace
  refine ⟨?_, ?_, ecfg_valid, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp only [tr, List.mem_singleton] at he; subst he; trivial
  · intro i j hij x y hx hy
    match i, j with
    | 0, 0 => omega
    | 0, j + 1 | i + 1, _ => simp [tr] at hx hy
  · rw [hproj]; exact validTrace_nil
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro i _ _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · intro k _ _ hk; match k with | 0 | k + 1 => simp [tr] at hk
  · intro _ j _ _ _ _ _ _ _ hj; match j with | 0 | j + 1 => simp [tr] at hj
  · intro i _ _ _ _ _ _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · refine ⟨fun j _ _ hj => by match j with | 0 | j + 1 => simp [tr] at hj,
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro i _ _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · refine ⟨fun pe hp => by rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial,
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro _ j _ _ _ _ _ _ hj; match j with | 0 | j + 1 => simp [tr] at hj
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · refine ⟨fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro i _ _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · refine ⟨fun i _ _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro i _
    refine ⟨fun _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro i _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro i _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp
    simp [connectionLive, proj, ended_nil]
  · refine ⟨?_, fun i _ _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
    intro i _ c hi
    match i with
    | 0 =>
      simp only [tr, List.getElem?_cons_zero, Option.some.injEq, Entry.user.injEq] at hi
      rcases hi with ⟨-, rfl⟩
      refine ⟨?_, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      intro l hl
      rcases hl with ⟨_, _, h⟩ | h
      · cases h
      · cases h
        refine ⟨rfl, fun _ _ hm => by simp [tr] at hm, fun _ _ hm => by simp [tr] at hm⟩
    | i + 1 => simp [tr] at hi
  · intro _ pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · refine ⟨⟨fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · refine ⟨fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            rfl,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ _ _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro _ j _ _ _ hj; match j with | 0 | j + 1 => simp [tr] at hj
  · intro _ _ hm; simp [tr] at hm
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro pe hp hab; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp
    simp at hab
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro i _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · refine ⟨fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · intro pe hp; rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial
  · refine ⟨fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · intro i _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun j _ _ hj => by match j with | 0 | j + 1 => simp [tr] at hj,
        fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
    · exact fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi
    · intro _ pe hp
      rw [hpref] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      trivial

/-! ## `RecReads` inversion helpers (quantifying over ALL `cs`) -/

private theorem phase_sent_syn (a : Agreed) (tx : Tx)
    (hsyn : tx.seg.header.flags.syn = true) :
    phase a [.sent tx] = .synSent := by
  have hest : established a [.sent tx] = false := rfl
  have hps : peerSyn [.sent tx] = none := rfl
  have hos : (ourSyns [.sent tx]).isEmpty = false := by
    simp [ourSyns, txs, Event.tx?, Segment.isSyn, hsyn]
  simp [phase, hest, hps, hos]

private theorem ended_sent_syn (tx : Tx) : ended [.sent tx] = false := rfl

/-- Any `RecReads` decomposition of a 2-event `[openActive, syn]` sub-log must
place both events in a single fresh incarnation `c` whose `c.pair = p`, so
`stateOf cs 2 aw` holds `[p]` regardless of which `cs` witness is chosen. -/
private theorem recReads_openActive_syn_tcbs {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {t1 : Nat} {la : Option AddressesRoutes.Address} {b : Bool} {r : Option (List Nat)}
    {tx : Tx} {sm : SendMore} {p : Pair AddressesRoutes.Address}
    {xOpen xSyn : Tagged Unit}
    (hOpen : xOpen.ev = .entry (.user t1 (.openActive la b r)))
    (hSyn : xSyn.ev = .entry (.sent tx sm))
    (hPair : xSyn.pair = some p)
    (hFlag : tx.seg.header.flags.syn = true)
    {cs : List (Inc Unit)}
    (hrr : RecReads cfgOf secret tolPpm cfg [xOpen, xSyn] cs)
    (aw : Option (Awaits AddressesRoutes.Address)) :
    (stateOf cs 2 aw).tcbs = [p] := by
  obtain ⟨⟨c, rest, rfl, -, hcar⟩, hlink, -, -, -, hlog, -, htags, -⟩ := hrr
  have hrest_nil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ =>
      exfalso
      have hend : ended c.proto = true := hlink.1.1
      simp only [List.map_cons, List.flatten_cons, List.map_nil] at hlog
      cases hown : c.own with
      | nil =>
        have hp : c.proto = [] := by simp [Conn.proto, Conn.log, hcar, hown, entries, proj]
        rw [hp, ended_nil] at hend; cases hend
      | cons e1 l1 =>
        rw [hown] at hlog
        simp only [List.cons_append, List.cons.injEq] at hlog
        rcases hlog with ⟨he1, hlog1⟩
        cases l1 with
        | nil =>
          have hp : c.proto = [] := by
            simp [Conn.proto, Conn.log, hcar, hown, ← he1, hOpen, entries, proj, Entry.event?]
          rw [hp, ended_nil] at hend; cases hend
        | cons e2 l2 =>
          simp only [List.cons_append, List.cons.injEq] at hlog1
          rcases hlog1 with ⟨he2, hlog2⟩
          cases l2 with
          | nil =>
            have hp : c.proto = [.sent tx] := by
              simp only [Conn.proto, Conn.log, hcar, hown, ← he1, ← he2, hOpen, hSyn, proj]
              rfl
            rw [hp, ended_sent_syn] at hend; cases hend
          | cons _ _ =>
            simp at hlog2
  subst hrest_nil
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hlog
  have hlen : c.own.length = 2 := by rw [← hlog]; rfl
  obtain ⟨c', hinc, htok⟩ := htags 1 xSyn rfl
  simp only [incAt, hlen, show (1 : Nat) < 2 by decide, ↓reduceIte, Option.some.injEq] at hinc
  subst hinc
  have hcp : c.pair = p := (htok.1 p hPair).symm
  have htake : c.own.take 2 = [xOpen.ev, xSyn.ev] := by
    rw [← hlog]; simp
  simp only [stateOf, current, hcar, List.nil_append, htake, hOpen, hSyn]
  have hproj : proj (entries ([.entry (.user t1 (.openActive la b r)), .entry (.sent tx sm)] : List (Ev Unit))) =
      [.sent tx] := rfl
  rw [hproj, ended_sent_syn, phase_sent_syn c.agreed tx hFlag]
  simp [hcp]

/-- Any `RecReads` decomposition of a 1-event `[evOpenActiveNone p1 t]` sub-log
forces the incarnation at index `0` to have `c.pair = p1` (port and remote
socket from `OpensOk`, local address from `OpenOk` via `network c.pair = some net`). -/
private theorem recReads_openActiveNone_pair {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {t : Nat} {cs : List (Inc Unit)}
    (hrr : RecReads cfgOf secret tolPpm cfg [evOpenActiveNone p1 t] cs) :
    ∃ c, incAt cs 0 = some c ∧ c.pair = p1 := by
  obtain ⟨⟨c0, rest, rfl, -, hcar⟩, hlink, -, -, -, hlog, -, htags, hoks⟩ := hrr
  have hrest_nil : rest = [] := by
    cases rest with
    | nil => rfl
    | cons _ _ =>
      exfalso
      have hend : ended c0.proto = true := hlink.1.1
      simp only [List.map_cons, List.flatten_cons, List.map_nil] at hlog
      cases hown : c0.own with
      | nil =>
        have hp : c0.proto = [] := by simp [Conn.proto, Conn.log, hcar, hown, entries, proj]
        rw [hp, ended_nil] at hend; cases hend
      | cons e1 l1 =>
        rw [hown] at hlog
        simp only [List.cons_append, List.cons.injEq] at hlog
        rcases hlog with ⟨he1, hlog1⟩
        cases l1 with
        | nil =>
          have hp : c0.proto = [] := by
            simp [Conn.proto, Conn.log, hcar, hown, ← he1, evOpenActiveNone, entries, proj, Entry.event?]
          rw [hp, ended_nil] at hend; cases hend
        | cons _ _ => simp at hlog1
  subst hrest_nil
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hlog
  obtain ⟨c, hinc, htok⟩ := htags 0 (evOpenActiveNone p1 t) rfl
  have hmem : c ∈ [c0] := incAt_mem [c0] 0 c hinc
  rw [List.mem_singleton] at hmem
  subst hmem
  have hopens : c.pair.localSocket.port = p1.localSocket.port ∧ c.pair.remoteSocket = p1.remoteSocket :=
    htok.2.2.2
  obtain ⟨net, hnet, -, htr⟩ := hoks c List.mem_cons_self
  have hopenOk : OpenOk net (entries c.log) := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hclog : entries c.log = [.user t (.openActive (some addr1) false none)] := by
    simp [Conn.log, hcar, ← hlog, evOpenActiveNone, p1, entries]
  rw [hclog] at hopenOk
  have hnetLocal : net.localAddress = addr1 :=
    (hopenOk.1 0 t (.openActive (some addr1) false none) rfl).1 addr1 (Or.inl ⟨false, none, rfl⟩) |>.1
  have hlocalAddr : c.pair.localSocket.address = addr1 := by
    unfold network at hnet
    cases hla : c.pair.localSocket.address <;> cases hra : c.pair.remoteSocket.address <;>
      simp [hla, hra] at hnet
    · subst hnet; simpa [Network.localAddress] using hnetLocal
    · subst hnet; simpa [Network.localAddress] using hnetLocal
  have hpairEq : c.pair = p1 := by
    cases hcp : c.pair with
    | mk ls rs =>
      cases ls with
      | mk la lp =>
        simp only [hcp] at hopens hlocalAddr
        rcases hopens with ⟨hlp, hrs⟩
        subst hlocalAddr; subst hlp; subst hrs; rfl
  exact ⟨c, hinc, hpairEq⟩

/-! ## R3-C9 + m1: 4-tuple uniqueness & `.openActive` collision (including `x.pair = none`) -/

/-- Positive witness log for `R3-C9`: record `1` opens and sends `<SYN>` for `p1`,
then record `2` opens and sends `<SYN>` for `p2 ≠ p1`. Both records have valid
endpoint traces starting with `.openActive`. -/
private def r3c9PosLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p2 2)
  , .conn 2 evSyn2 ]

private def r3c9PosCs : Nat → List (Inc Unit)
  | 1 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev, evSyn1.ev]⟩, p1⟩]
  | 2 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p2 2).ev, evSyn2.ev]⟩, p2⟩]
  | _ => []

private theorem r3c9Pos_recordAt_1_after_2 :
    (recordAt r3c9PosCs (r3c9PosLog.take 2) 1).tcbs = [p1] := by
  have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
  have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
  have hsub : (subLog 1 (r3c9PosLog.take 2)).length = 2 := rfl
  simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append, List.take_succ_cons,
    List.take_nil, hproj, ended_sent_syn, hp]
  rfl

private theorem r3c9Pos_recordAt_1_after_4 :
    (recordAt r3c9PosCs r3c9PosLog 1).tcbs = [p1] := by
  have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
  have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
  have hsub : (subLog 1 r3c9PosLog).length = 2 := rfl
  simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append, List.take_succ_cons,
    List.take_nil, hproj, ended_sent_syn, hp]
  rfl

private theorem r3c9Pos_recordAt_2_after_4 :
    (recordAt r3c9PosCs r3c9PosLog 2).tcbs = [p2] := by
  have hproj : proj (entries [(evOpenActive p2 2).ev, evSyn2.ev]) = [.sent syn2Tx] := rfl
  have hp : phase exWireAgreed [.sent syn2Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
  have hsub : (subLog 2 r3c9PosLog).length = 2 := rfl
  simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append, List.take_succ_cons,
    List.take_nil, hproj, ended_sent_syn, hp]
  rfl

private theorem r3c9Pos_recReads_1 :
    RecReads exWireCfgOf 0 0 ecfg (subLog 1 r3c9PosLog) (r3c9PosCs 1) := by
  have hsub : subLog 1 r3c9PosLog = [evOpenActive p1 1, evSyn1] := rfl
  rw [hsub]
  refine ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, trivial, ?_, rfl, ?_, ?_, ?_⟩
  · intro c hc hend
    simp only [r3c9PosCs, List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hpr : (⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev, evSyn1.ev]⟩ : Conn Unit).proto =
        [.sent syn1Tx] := rfl
    rw [hpr, ended_sent_syn] at hend; cases hend
  · refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_)
      (List.Pairwise.cons (fun _ hb => by cases hb) List.Pairwise.nil)
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    simp [Ev.time, Entry.time, evOpenActive, evSyn1, syn1Tx, exWireSend] at hta htb
    omega
  · intro k x hx
    match k with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, rfl, rfl⟩
      intro _ _ _ h; simp [evOpenActive, Ev.ends] at h
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, trivial⟩
      intro lp rp la h
      simp only [evSyn1, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide +kernel, by decide +kernel, rfl⟩
    | k + 2 => simp at hx
  · intro c hc
    simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
    refine ⟨net12, network_p1, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial
    · exact ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg exWireAgreed
        _ false).mp (endpointTrace_openActive_syn 1 syn1Tx (Nat.le_refl 1) wireSynTrace
        (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
        (by unfold IsnFormulaOk; decide +kernel))).1

private theorem r3c9Pos_recReads_2 :
    RecReads exWireCfgOf 0 0 ecfg (subLog 2 r3c9PosLog) (r3c9PosCs 2) := by
  have hsub : subLog 2 r3c9PosLog = [evOpenActive p2 2, evSyn2] := rfl
  rw [hsub]
  refine ⟨⟨_, [], rfl, rfl, rfl⟩, trivial, trivial, trivial, ?_, rfl, ?_, ?_, ?_⟩
  · intro c hc hend
    simp only [r3c9PosCs, List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hpr : (⟨.fresh, exWireAgreed, [], [(evOpenActive p2 2).ev, evSyn2.ev]⟩ : Conn Unit).proto =
        [.sent syn2Tx] := rfl
    rw [hpr, ended_sent_syn] at hend; cases hend
  · refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_)
      (List.Pairwise.cons (fun _ hb => by cases hb) List.Pairwise.nil)
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb; subst hb
    simp [Ev.time, Entry.time, evOpenActive, evSyn2, syn2Tx] at hta htb
    omega
  · intro k x hx
    match k with
    | 0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, rfl, rfl⟩
      intro _ _ _ h; simp [evOpenActive, Ev.ends] at h
    | 1 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      refine ⟨_, rfl, fun _ h => (Option.some.inj h).symm, fun _ => rfl, ?_, trivial⟩
      intro lp rp la h
      simp only [evSyn2, Ev.ends, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide +kernel, by decide +kernel, rfl⟩
    | k + 2 => simp at hx
  · intro c hc
    simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
    refine ⟨net12, network_p2, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial
    · exact ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg exWireAgreed
        _ false).mp (endpointTrace_openActive_syn 2 syn2Tx (Nat.le_refl 2) syn2_validTrace
        (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
        (by unfold IsnFormulaOk; decide +kernel))).1

/-- `R3-C9` positive witness (`m9` upgraded): two distinct live records (`nm = 1`
and `nm = 2`) owning different 4-tuples (`p1 ≠ p2`) with genuine `.openActive` +
wire `<SYN>` endpoint logs satisfy FULL `(HostForm.form ...).Allowed`. -/
theorem r3c9_pos_two_connections_allowed :
    (HostForm.form Unit exWireCfgOf 0 0 ecfg).Allowed r3c9PosLog ∧
    p1 ∈ (recordAt r3c9PosCs (r3c9PosLog.take 2) 1).tcbs ∧
    p1 ∈ (recordAt r3c9PosCs r3c9PosLog 1).tcbs ∧
    p2 ∈ (recordAt r3c9PosCs r3c9PosLog 2).tcbs ∧
    p1 ≠ p2 := by
  refine ⟨⟨r3c9PosCs, ?recs, ?rules⟩, ?live1, ?live1End, ?live2End, p1_ne_p2⟩
  · intro nm hnm
    simp only [r3c9PosLog, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · exact r3c9Pos_recReads_1
    · exact r3c9Pos_recReads_1
    · exact r3c9Pos_recReads_2
    · exact r3c9Pos_recReads_2
  · -- HostRules
    refine ⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?listUniq, ?toListen, ?times⟩
    · intro i e hi
      match i with
      | 0 | 1 | 2 | 3 => simp [r3c9PosLog] at hi; subst hi; trivial
      | i + 4 => simp [r3c9PosLog] at hi
    · intro i nm x hi hpass
      match i with
      | 0 | 1 | 2 | 3 =>
        simp [r3c9PosLog] at hi; rcases hi with ⟨-, rfl⟩
        rcases hpass with ⟨_, _, h⟩
        simp [evOpenActive, evSyn1, evSyn2] at h
      | i + 4 => simp [r3c9PosLog] at hi
    · intro i _ _ _ hi
      match i with
      | 0 | 1 | 2 | 3 | i + 4 => simp [r3c9PosLog] at hi
    · intro i nm₁ nm₂ p hne h1 h2
      have hrec : ∀ nm, (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs ≠ [] →
          (nm = 1 ∧ (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs = [p1]) ∨
          (nm = 2 ∧ (recordAt r3c9PosCs (r3c9PosLog.take i) nm).tcbs = [p2]) := by
        intro nm hnonempty
        cases nm with
        | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hnonempty
        | succ n =>
          cases n with
          | zero =>
            left; refine ⟨rfl, ?_⟩
            match i with
            | 0 =>
              have h0 : (recordAt r3c9PosCs (r3c9PosLog.take 0) 1).tcbs = [] := rfl
              rw [h0] at hnonempty; exact absurd rfl hnonempty
            | 1 => rfl
            | i + 2 =>
              have hsub : (subLog 1 (r3c9PosLog.take (i + 2))).length = 2 := by
                match i with
                | 0 => rfl
                | 1 => rfl
                | n + 2 =>
                  rw [List.take_of_length_le (show r3c9PosLog.length ≤ n + 2 + 2 by
                    simp [r3c9PosLog])]
                  rfl
              have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
              have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
              simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append,
                List.take_succ_cons, List.take_nil, hproj, ended_sent_syn, hp]
              rfl
          | succ m =>
            cases m with
            | zero =>
              right; refine ⟨rfl, ?_⟩
              match i with
              | 0 =>
                have h0 : (recordAt r3c9PosCs (r3c9PosLog.take 0) 2).tcbs = [] := rfl
                rw [h0] at hnonempty; exact absurd rfl hnonempty
              | 1 =>
                have h1 : (recordAt r3c9PosCs (r3c9PosLog.take 1) 2).tcbs = [] := rfl
                rw [h1] at hnonempty; exact absurd rfl hnonempty
              | 2 =>
                have h2 : (recordAt r3c9PosCs (r3c9PosLog.take 2) 2).tcbs = [] := rfl
                rw [h2] at hnonempty; exact absurd rfl hnonempty
              | 3 => rfl
              | i + 4 =>
                have hsub : (subLog 2 (r3c9PosLog.take (i + 4))).length = 2 := by
                  rw [List.take_of_length_le (show r3c9PosLog.length ≤ i + 4 by
                    simp [r3c9PosLog])]
                  rfl
                have hproj : proj (entries [(evOpenActive p2 2).ev, evSyn2.ev]) = [.sent syn2Tx] := rfl
                have hp : phase exWireAgreed [.sent syn2Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
                simp only [recordAt, hsub, stateOf, current, r3c9PosCs, List.nil_append,
                  List.take_succ_cons, List.take_nil, hproj, ended_sent_syn, hp]
                rfl
            | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hnonempty
      rcases hrec nm₁ (List.ne_nil_of_mem h1) with ⟨rfl, ht1⟩ | ⟨rfl, ht1⟩ <;>
      rcases hrec nm₂ (List.ne_nil_of_mem h2) with ⟨rfl, ht2⟩ | ⟨rfl, ht2⟩
      · exact hne rfl
      · rw [ht1, List.mem_singleton] at h1; rw [ht2, List.mem_singleton] at h2
        exact p1_ne_p2 (h1.symm.trans h2)
      · rw [ht1, List.mem_singleton] at h1; rw [ht2, List.mem_singleton] at h2
        exact p1_ne_p2 (h2.symm.trans h1)
      · exact hne rfl
    · intro i nm x _ _ _ _ p hi hev hpair nm' hne' hmem
      match i with
      | 0 =>
        simp only [r3c9PosLog, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩
        cases nm' with
        | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
        | succ n =>
          cases n with
          | zero => exact hne' rfl
          | succ m =>
            cases m with
            | zero =>
              have h0 : (recordAt r3c9PosCs (r3c9PosLog.take 0) 2).tcbs = [] := rfl
              rw [h0] at hmem; cases hmem
            | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
      | 1 =>
        simp only [r3c9PosLog, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨-, rfl⟩; simp [evSyn1] at hev
      | 2 =>
        simp only [r3c9PosLog, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨rfl, rfl⟩
        have hp2 : p = p2 := by
          rcases hpair with h | ⟨c, hinc, rfl⟩
          · simp [evOpenActive] at h; exact h.symm
          · simp [subLog, r3c9PosLog, r3c9PosCs, incAt] at hinc; subst hinc; rfl
        subst hp2
        cases nm' with
        | zero => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
        | succ n =>
          cases n with
          | zero =>
            rw [r3c9Pos_recordAt_1_after_2, List.mem_singleton] at hmem
            exact p1_ne_p2 hmem.symm
          | succ m =>
            cases m with
            | zero => exact hne' rfl
            | succ _ => simp [recordAt, stateOf, current, r3c9PosCs] at hmem
      | 3 =>
        simp only [r3c9PosLog, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, HostEv.conn.injEq] at hi
        rcases hi with ⟨-, rfl⟩; simp [evSyn2] at hev
      | i + 4 => simp [r3c9PosLog] at hi
    · -- listener uniqueness (neither record ever passively opens)
      intro i nm₁ _ aw₁ _ _ h1
      have hnone : ∀ n, (recordAt r3c9PosCs (r3c9PosLog.take i) n).listening = [] := by
        intro n
        have htk : r3c9PosLog.take i = [] ∨
            r3c9PosLog.take i = [.conn 1 (evOpenActive p1 1)] ∨
            r3c9PosLog.take i = [.conn 1 (evOpenActive p1 1), .conn 1 evSyn1] ∨
            r3c9PosLog.take i = [.conn 1 (evOpenActive p1 1), .conn 1 evSyn1, .conn 2 (evOpenActive p2 2)] ∨
            r3c9PosLog.take i = r3c9PosLog := by
          match i with
          | 0 => exact Or.inl rfl
          | 1 => exact Or.inr (Or.inl rfl)
          | 2 => exact Or.inr (Or.inr (Or.inl rfl))
          | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          | n + 4 =>
            exact Or.inr (Or.inr (Or.inr (Or.inr
              (List.take_of_length_le (show r3c9PosLog.length ≤ n + 4 by simp [r3c9PosLog])))))
        have haw : awaitsAt n (r3c9PosLog.take i) = none := by
          rcases htk with h | h | h | h | h <;> rw [h] <;>
            (cases n with
             | zero => rfl
             | succ m =>
               cases m with
               | zero => rfl
               | succ k =>
                 cases k with
                 | zero => rfl
                 | succ _ => simp [awaitsAt, subLog, r3c9PosLog])
        unfold recordAt stateOf
        rw [haw]
        cases current (r3c9PosCs n) (subLog n (r3c9PosLog.take i)).length with
        | none => rfl
        | some p =>
          dsimp only
          split
          · rfl
          · split
            · split
              · rfl
              · split <;> rfl
            · rfl
      rw [hnone nm₁] at h1; cases h1
    · -- ToListenOk (neither incarnation is ended)
      intro nm hnm idx c hget hend
      simp only [r3c9PosLog, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
      rcases hnm with rfl | rfl | rfl | rfl <;>
      · simp only [r3c9PosCs] at hget
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          rw [← hget] at hend
          exact absurd hend (by decide +kernel)
        | succ _ => simp at hget
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons ?_ List.Pairwise.nil)))
      · intro b hb ta tb hta htb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;>
        · simp [HostEv.time, Ev.time, Entry.time, evOpenActive, evSyn1, evSyn2,
            syn1Tx, exWireSend, syn2Tx] at hta htb
          omega
      · intro b hb ta tb hta htb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl <;>
        · simp [HostEv.time, Ev.time, Entry.time, evOpenActive, evSyn1, evSyn2,
            syn1Tx, exWireSend, syn2Tx] at hta htb
          omega
      · intro b hb ta tb hta htb
        simp only [List.mem_singleton] at hb; subst hb
        simp [HostEv.time, Ev.time, Entry.time, evOpenActive, evSyn2, syn2Tx] at hta htb
        omega
      · intro _ hb; cases hb
  · rw [r3c9Pos_recordAt_1_after_2]; exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_1_after_4]; exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_2_after_4]; exact List.mem_singleton.mpr rfl

/-- Negative witness (1) for `R3-C9`: two distinct records (`nm = 1` and `nm = 2`)
each starting with `.openActive` and sending `<SYN>` for the identical 4-tuple `p1`. -/
private def r3c9NegDupLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p1 2)
  , .conn 2 evSyn1At2 ]

/-- `R3-C9` negative witness (1, `m9` upgraded): two distinct records (`1 ≠ 2`)
simultaneously holding live TCBs for `p1` are NOT `Allowed` for ANY `cs`. -/
theorem r3c9_neg_duplicate_four_tuple_not_allowed :
    ¬ (HostForm.form Unit exWireCfgOf 0 0 ecfg).Allowed r3c9NegDupLog := by
  rintro ⟨cs, hrecs, hrules⟩
  have hrr1 := hrecs 1 (by simp [r3c9NegDupLog, names])
  have hrr2 := hrecs 2 (by simp [r3c9NegDupLog, names])
  simp only [r3c9NegDupLog, subLog, ↓reduceIte, show ¬ ((2 : Nat) = 1) by decide,
    show ¬ ((1 : Nat) = 2) by decide] at hrr1 hrr2
  have ht1 : (recordAt cs (r3c9NegDupLog.take 4) 1).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 1 (r3c9NegDupLog.take 4)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr1 _
  have ht2 : (recordAt cs (r3c9NegDupLog.take 4) 2).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 2 (r3c9NegDupLog.take 4)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr2 _
  have huniq := hrules.2.2.1 4 1 2 p1 (by decide) (by rw [ht1]; exact List.mem_singleton.mpr rfl)
  exact huniq (by rw [ht2]; exact List.mem_singleton.mpr rfl)

/-- Negative witness (2) for `R3-C9`: record `2` issues `.openActive` for `p1`
(with `x.pair = some p1`) while record `1` already holds a live TCB for `p1`. -/
private def r3c9NegOpenLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p1 2) ]

/-- `R3-C9` negative witness (2, `m9` upgraded): record `2` issuing `.openActive`
for `p1` while record `1` holds a live TCB for `p1` is NOT `Allowed` for ANY `cs`. -/
theorem r3c9_neg_openActive_collision_not_allowed :
    ¬ (HostForm.form Unit exWireCfgOf 0 0 ecfg).Allowed r3c9NegOpenLog := by
  rintro ⟨cs, hrecs, hrules⟩
  have hrr1 := hrecs 1 (by simp [r3c9NegOpenLog, names])
  simp only [r3c9NegOpenLog, subLog, ↓reduceIte, show ¬ ((2 : Nat) = 1) by decide] at hrr1
  have ht1 : (recordAt cs (r3c9NegOpenLog.take 2) 1).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 1 (r3c9NegOpenLog.take 2)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr1 _
  have hno := hrules.2.2.2.1 2 2 (evOpenActive p1 2) 2 (some addr1) false none p1
    rfl rfl (Or.inl rfl) 1 (by decide)
  exact hno (by rw [ht1]; exact List.mem_singleton.mpr rfl)

/-- Negative witness (3, `m1`): record `2` issues `.openActive` for `p1` with
`x.pair = none` while record `1` already holds a live TCB for `p1`. -/
private def r3c9NegOpenNoneLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActiveNone p1 2) ]

private def r3c9NegOpenNoneCs : Nat → List (Inc Unit)
  | 1 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev, evSyn1.ev]⟩, p1⟩]
  | 2 => [⟨⟨.fresh, exWireAgreed, [], [(evOpenActiveNone p1 2).ev]⟩, p1⟩]
  | _ => []

/-- `m1` negative witness (1): tagging record `2`'s `.openActive` with `x.pair = none`
no longer bypasses `HostForm.HostRules` when `cs 2` is for `p1`. -/
theorem r3c9_m1_neg_openActive_pair_none_violates_hostRules :
    ¬ HostRules r3c9NegOpenNoneLog r3c9NegOpenNoneCs := by
  intro h
  have hlive : p1 ∈ (recordAt r3c9NegOpenNoneCs (r3c9NegOpenNoneLog.take 2) 1).tcbs := by
    have hsub : (subLog 1 (r3c9NegOpenNoneLog.take 2)).length = 2 := rfl
    have hproj : proj (entries [(evOpenActive p1 1).ev, evSyn1.ev]) = [.sent syn1Tx] := rfl
    have hp : phase exWireAgreed [.sent syn1Tx] = .synSent := phase_sent_syn _ _ (by decide +kernel)
    simp only [recordAt, hsub, stateOf, current, r3c9NegOpenNoneCs, List.nil_append,
      List.take_succ_cons, List.take_nil, hproj, ended_sent_syn, hp]
    exact List.mem_singleton.mpr rfl
  have hinc : incAt (r3c9NegOpenNoneCs 2) (subLog 2 (r3c9NegOpenNoneLog.take 2)).length =
      some ⟨⟨.fresh, exWireAgreed, [], [(evOpenActiveNone p1 2).ev]⟩, p1⟩ := rfl
  have hno := h.2.2.2.1 2 2 (evOpenActiveNone p1 2) 2 (some addr1) false none p1
    rfl rfl (Or.inr ⟨_, hinc, rfl⟩) 1 (by decide)
  exact hno hlive

/-- `m1` negative witness (2, full `Allowed` over ALL `cs`): record `2` issuing
`.openActive` for `p1` with `x.pair = none` while record `1` holds a live TCB for
`p1` is NOT `Allowed` for ANY `cs`. -/
theorem r3c9_m1_neg_openActive_pair_none_not_allowed :
    ¬ (HostForm.form Unit exWireCfgOf 0 0 ecfg).Allowed r3c9NegOpenNoneLog := by
  rintro ⟨cs, hrecs, hrules⟩
  have hrr1 := hrecs 1 (by simp [r3c9NegOpenNoneLog, names])
  have hrr2 := hrecs 2 (by simp [r3c9NegOpenNoneLog, names])
  simp only [r3c9NegOpenNoneLog, subLog, ↓reduceIte, show ¬ ((2 : Nat) = 1) by decide,
    show ¬ ((1 : Nat) = 2) by decide] at hrr1 hrr2
  have ht1 : (recordAt cs (r3c9NegOpenNoneLog.take 2) 1).tcbs = [p1] := by
    unfold recordAt
    have hlen : (subLog 1 (r3c9NegOpenNoneLog.take 2)).length = 2 := rfl
    rw [hlen]
    exact recReads_openActive_syn_tcbs rfl rfl rfl (by decide +kernel) hrr1 _
  obtain ⟨c2, hinc2, hpair2⟩ := recReads_openActiveNone_pair hrr2
  have hsub2len : (subLog 2 (r3c9NegOpenNoneLog.take 2)).length = 0 := rfl
  have hno := hrules.2.2.2.1 2 2 (evOpenActiveNone p1 2) 2 (some addr1) false none p1
    rfl rfl (Or.inr ⟨c2, by rw [hsub2len]; exact hinc2, hpair2⟩) 1 (by decide)
  exact hno (by rw [ht1]; exact List.mem_singleton.mpr rfl)

/-! ## R3-m5 (`m9` upgraded): Cross-incarnation timestamp monotonicity & `localAddress` consistency -/

/-- Incarnation 1 validly opens passively, closes, and ends via `.userClose` at `t = 100`. -/
private def inc1At100 : Conn Unit := ⟨.fresh, exWireAgreed, [], passiveClosedEvs 100⟩

/-- Incarnation 2 starts fresh at `t = 150 ≥ 100` (monotonic). -/
private def inc2At150 : Conn Unit := ⟨.fresh, exWireAgreed, [], [evOpenPassive 150]⟩

/-- Incarnation 2 starts fresh at `t = 50 < 100` (non-monotonic). -/
private def inc2At50 : Conn Unit := ⟨.fresh, exWireAgreed, [], [evOpenPassive 50]⟩

/-- All 7 non-timestamp clauses of `Reads` hold for `[inc1At100, inc2]` for ANY `t2`
(proving that `Linked`, `Reopens`, last-log, `Ev.Ok`, and FULL `EndpointTrace`
hold for both incarnations). -/
private theorem r3m5_two_inc_non_time_clauses (t2 : Nat) :
    let inc2 : Conn Unit := ⟨.fresh, exWireAgreed, [], [evOpenPassive t2]⟩
    let cs : List (Conn Unit) := [inc1At100, inc2]
    let log : List (Ev Unit) := passiveClosedEvs 100 ++ [evOpenPassive t2]
    (∃ c rest, cs = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
    Linked none cs ∧ Reopens exWireCfgOf 0 net12 0 cs ∧
    (∀ c, cs.getLast? = some c → ended c.proto = true → nextStart c = .fresh) ∧
    log = (cs.map Conn.own).flatten ∧
    (∀ e ∈ log, e.Ok net12) ∧
    ∀ c ∈ cs, EndpointTrace exWireCfgOf 0 net12 0 ecfg c.agreed (entries c.log)
      c.start.isReopened := by
  refine ⟨⟨inc1At100, [⟨.fresh, exWireAgreed, [], [evOpenPassive t2]⟩], rfl, rfl, rfl⟩,
    ⟨⟨rfl, Or.inl rfl, rfl⟩, trivial⟩,
    ⟨fun h => Start.noConfusion h, trivial⟩,
    ?_, rfl, ?_, ?_⟩
  · intro c hc hend
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hpr : (⟨.fresh, exWireAgreed, [], [evOpenPassive t2]⟩ : Conn Unit).proto = [] := rfl
    rw [hpr, ended_nil] at hend; cases hend
  · intro e he
    simp only [passiveClosedEvs, evOpenPassive, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> trivial
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact endpointTrace_passive_closed 100
    · exact endpointTrace_passive_only t2

/-- `R3-m5` positive witness (`m9` upgraded): genuine two-incarnation log with
non-decreasing timestamps (`t = 100` then `t = 150`) satisfies FULL
`(TcpProtoSpec.form ...).Allowed`. -/
theorem r3m5_pos_two_inc_allowed :
    (TcpProtoSpec.form Unit exWireCfgOf 0 net12 0 ecfg).Allowed
      (passiveClosedEvs 100 ++ [evOpenPassive 150]) := by
  obtain ⟨hfirst, hlink, hreop, hlast, hlog, hok, htr⟩ := r3m5_two_inc_non_time_clauses 150
  refine ⟨[inc1At100, inc2At150], hfirst, hlink, hreop, fun c hc hend => Or.inl (hlast c hc hend), hlog, ?_, hok,
    fun c hc => ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg c.agreed
      (entries c.log) c.start.isReopened).mp (htr c hc)).1⟩
  simp only [passiveClosedEvs, List.cons_append, List.nil_append]
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ List.Pairwise.nil)))
  · intro b hb ta tb hta htb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;>
    · simp only [Ev.time, Entry.time, Event.time, evOpenPassive, Option.some.injEq] at hta htb; omega
  · intro b hb ta tb hta htb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;>
    · simp only [Ev.time, Entry.time, Event.time, evOpenPassive, Option.some.injEq] at hta htb; omega
  · intro b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [Ev.time, Entry.time, Event.time, evOpenPassive, Option.some.injEq] at hta htb; omega
  · intro _ hb; cases hb

/-- `R3-m5` negative witness (`m9` upgraded, part 1): the genuine two-incarnation
log `[inc1At100, inc2At50]` satisfies EVERY non-timestamp clause of `Reads`
(including `Linked`, `Reopens`, and FULL `EndpointTrace` for both incarnations),
so ONLY the cross-incarnation `Pairwise` timestamp clause rejects it. -/
theorem r3m5_neg_two_inc_only_pairwise_fails :
    (∃ c rest, [inc1At100, inc2At50] = c :: rest ∧ c.start = .fresh ∧ c.carried = []) ∧
    Linked none [inc1At100, inc2At50] ∧
    Reopens exWireCfgOf 0 net12 0 [inc1At100, inc2At50] ∧
    (∀ c ∈ [inc1At100, inc2At50],
      EndpointTrace exWireCfgOf 0 net12 0 ecfg c.agreed (entries c.log) c.start.isReopened) ∧
    ¬ (TcpProtoSpec.form Unit exWireCfgOf 0 net12 0 ecfg).Allowed
        (passiveClosedEvs 100 ++ [evOpenPassive 50]) := by
  obtain ⟨hfirst, hlink, hreop, -, -, -, htr⟩ := r3m5_two_inc_non_time_clauses 50
  refine ⟨hfirst, hlink, hreop, htr, ?_⟩
  rintro ⟨_, hreads⟩
  have hpw := hreads.2.2.2.2.2.1
  simp only [passiveClosedEvs, List.cons_append, List.nil_append, List.pairwise_cons] at hpw
  have hmem : evOpenPassive 50 ∈
      [.entry (.user 100 .close), .entry (.wire (.closed 100 .userClose)), evOpenPassive 50] := by
    simp
  have hle := hpw.1 (evOpenPassive 50) hmem 100 50 rfl rfl
  omega

/-- Host-level `R3-m5` negative witness: decreasing timestamps across incarnations
on a host record violate `(HostForm.form ...).Allowed` for EVERY `cs`. -/
private def r3m5NegTimeHostLog : List (HostEv Unit) :=
  (passiveClosedEvs 100 ++ [evOpenPassive 50]).map fun e => .conn 1 ⟨some p1, none, e⟩

theorem r3m5_neg_host_decreasing_timestamps_not_allowed :
    ¬ (HostForm.form Unit exWireCfgOf 0 0 ecfg).Allowed r3m5NegTimeHostLog := by
  rintro ⟨_, -, hrules⟩
  have hpw := hrules.2.2.2.2.2.2
  simp only [r3m5NegTimeHostLog, passiveClosedEvs, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, List.pairwise_cons] at hpw
  have hmem : HostEv.conn 1 ⟨some p1, none, evOpenPassive 50⟩ ∈
      [ HostEv.conn 1 ⟨some p1, none, .entry (.user 100 .close)⟩
      , HostEv.conn 1 ⟨some p1, none, .entry (.wire (.closed 100 .userClose))⟩
      , HostEv.conn 1 ⟨some p1, none, evOpenPassive 50⟩ ] := by
    simp
  have hle := hpw.1 (.conn 1 ⟨some p1, none, evOpenPassive 50⟩) hmem 100 50 rfl rfl
  omega

/-- A 20-byte fixed-header TCP RST segment (srcPort = 80, dstPort = 12345, DO = 5, RST = 1)
with valid IPv4 TCP checksum over `net12`. -/
private def rstBytesZero : Bytes :=
  beBytes 2 80 ++ beBytes 2 12345 ++ beBytes 4 0 ++ beBytes 4 0 ++
    [0x50, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def rstChecksum : Nat := computedChecksum net12 rstBytesZero

private def rstBytes : Bytes :=
  (rstBytesZero.set 16 (UInt8.ofNat (rstChecksum / 256))).set 17 (UInt8.ofNat (rstChecksum % 256))

private def rstSeg : Segment :=
  { header := parseHeader rstBytes, options := [], data := [] }

private def mkRstArriving (reportedLocal : AddressesRoutes.Address) : Arriving :=
  { source := addr2
    destination := addr1
    s := { bytes := rstBytes
           facts := { segment := (), broadcastDestination := false, sourceValid := true
                      more := false, ce := false, returnRoute := none }
           ip := { localAddress := reportedLocal, ipOptions := [] } }
    seg := rstSeg }

private def mkDiscardSegIn (reportedLocal : AddressesRoutes.Address) : SegmentIn :=
  { bytes := []
    facts := { segment := (), broadcastDestination := false, sourceValid := true
               more := false, ce := false, returnRoute := none }
    ip := { localAddress := reportedLocal, ipOptions := [] } }

private theorem rstBytes_received :
    Received net12 rstBytes (.accept rstSeg) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, by decide +kernel, ?_⟩
  have hopt : optionArea rstBytes = [] := by decide +kernel
  rw [hopt]
  exact OptionsTolerated.nil

private theorem rstArriving_accepted (reportedLocal : AddressesRoutes.Address) :
    (mkRstArriving reportedLocal).Accepted :=
  ⟨net12, rfl, rstBytes_received⟩

/-- `R3-m5` positive witness (`.closed` event): `a.s.ip.localAddress = a.destination`
satisfies `HostForm.EvOk`. -/
theorem r3m5_pos_closed_localAddress_evOk :
    EvOk (fun _ => ([] : List (Inc Unit))) []
      (.closed 10 (mkRstArriving addr1) none) := by
  refine ⟨rfl, rstArriving_accepted addr1, trivial, ?_⟩
  refine ⟨by simp [held, names], by simp [held, names], ?_⟩
  have hrst : (mkRstArriving addr1).arrival.segment.header.flags.rst = true := by decide +kernel
  simp [ClosedOk, hrst]

/-- `R3-m5` positive witness (`.discarded` event): `s.ip.localAddress = dst`
satisfies `HostForm.EvOk`. -/
theorem r3m5_pos_discarded_localAddress_evOk :
    EvOk (fun _ => ([] : List (Inc Unit))) []
      (.discarded 20 addr2 addr1 (mkDiscardSegIn addr1) .tooShort) := by
  refine ⟨rfl, net12, rfl, ?_⟩
  change ([] : Bytes).length < fixedHeaderLen
  decide

private def r3m5PosHostLog : List (HostEv Unit) :=
  [ .closed 10 (mkRstArriving addr1) none
  , .discarded 20 addr2 addr1 (mkDiscardSegIn addr1) .tooShort ]

/-- `R3-m5` positive witness (whole host): non-decreasing timestamps (`10 ≤ 20`) across
host events together with matching `localAddress = destination` / `dst` satisfy full
`HostForm.HostRules`. -/
theorem r3m5_pos_hostRules_monotonic_and_localAddress :
    HostRules r3m5PosHostLog (fun _ => []) := by
  refine ⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?listUniq, ?toListen, ?times⟩
  · intro i e hi
    match i with
    | 0 => simp [r3m5PosHostLog] at hi; subst hi; exact r3m5_pos_closed_localAddress_evOk
    | 1 => simp [r3m5PosHostLog] at hi; subst hi; exact r3m5_pos_discarded_localAddress_evOk
    | i + 2 => simp [r3m5PosHostLog] at hi
  · intro i _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro i _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro _ _ _ _ _ h1; simp [recordAt, stateOf, current] at h1
  · intro i _ _ _ _ _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro _ _ _ _ _ _ h1; simp [recordAt, stateOf, current] at h1
  · intro _ hnm; simp [r3m5PosHostLog, names] at hnm
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ hb => by cases hb) List.Pairwise.nil)
    intro b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp [HostEv.time] at hta htb; omega

/-- `R3-m5` negative witness (`.closed` mismatch): `a.s.ip.localAddress ≠ a.destination`
violates `HostForm.EvOk`. -/
theorem r3m5_neg_closed_localAddress_mismatch_violates_evOk
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk cs pre (.closed 10 (mkRstArriving addr2) none) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

/-- `R3-m5` negative witness (`.discarded` mismatch): `s.ip.localAddress ≠ dst`
violates `HostForm.EvOk`. -/
theorem r3m5_neg_discarded_localAddress_mismatch_violates_evOk
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk cs pre (.discarded 20 addr2 addr1 (mkDiscardSegIn addr2) .tooShort) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

/-! ## M6: RFC 9293 §3.9.2.2 MUST-54 ICMP demultiplexing in `HostForm.EvOk` -/

private def mkOrigIpv4Header (srcBytes dstBytes : Bytes) : Bytes :=
  [0x45, 0, 0, 40, 0, 0, 0x40, 0, 64, 6, 0, 0] ++ srcBytes ++ dstBytes

private def mkIcmpError4 (proto : Nat) (srcIp dstIp : Bytes)
    (srcPort dstPort : UInt16) (seq : UInt32) : IcmpError Unit :=
  { control :=
      { ipv6 := false
        source := [10, 0, 0, 2]
        destination := [10, 0, 0, 1]
        hopLimit := 64
        fragmentHeader := false
        header := []
        specDest := none
        bytes := [3, 1, 0, 0, 0, 0, 0, 0] }
    protocol := proto
    originalHeader := mkOrigIpv4Header srcIp dstIp
    quoted := beBytes 2 srcPort.toNat ++ beBytes 2 dstPort.toNat ++ beBytes 4 seq.toNat
    message := () }

private def icmpForP1 : IcmpError Unit :=
  mkIcmpError4 6 [10, 0, 0, 1] [10, 0, 0, 2] 12345 80 1000

private def icmpForP2 : IcmpError Unit :=
  mkIcmpError4 6 [10, 0, 0, 1] [10, 0, 0, 2] 12346 80 1000

private def icmpWrongIp : IcmpError Unit :=
  mkIcmpError4 6 [10, 0, 0, 2] [10, 0, 0, 1] 12345 80 1000

private def icmpWrongProto : IcmpError Unit :=
  mkIcmpError4 17 [10, 0, 0, 1] [10, 0, 0, 2] 12345 80 1000

theorem truncated_tcp_icmp_quote_has_no_pair (n : Nat) (h : n < 8) :
    icmpQuotedPair { icmpForP1 with quoted := icmpForP1.quoted.take n } = none := by
  simp [icmpQuotedPair, Nat.not_le_of_lt h]

theorem family_inconsistent_tcp_icmp_quote_has_no_pair :
    icmpQuotedPair
      { icmpForP1 with originalHeader := 0x60 :: icmpForP1.originalHeader.drop 1 } = none := by
  decide +kernel

theorem incomplete_icmp_control_has_no_pair :
    icmpQuotedPair
      { icmpForP1 with control := { icmpForP1.control with bytes := [3] } } = none := by
  decide +kernel

theorem complete_ipv6_tcp_icmp_quote_has_pair :
    let e := { icmpForP1 with
      control := { icmpForP1.control with ipv6 := true }
      originalHeader := [0x60] ++ List.replicate 22 0 ++ [1] ++ List.replicate 15 0 ++ [2] }
    icmpQuotedPair e = some ⟨⟨.v6 1, 12345⟩, ⟨.v6 2, 80⟩⟩ := by
  decide +kernel

/-- `M6` positive witness (MUST-54): an IPv4 ICMP error quoting `p1`'s IP addresses
and TCP ports (`protocol = 6`) delivered to live TCB `p1` (record `1`) satisfies
`HostForm.EvOk`. -/
theorem m6_pos_icmp_demux_evOk :
    icmpQuotedPair icmpForP1 = some p1 ∧
    EvOk r3c9PosCs (r3c9PosLog.take 2)
      (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpForP1)⟩) := by
  have hq : icmpQuotedPair icmpForP1 = some p1 := by decide +kernel
  refine ⟨hq, p1, rfl, hq, ?_, fun _ h => (Option.some.inj h).symm⟩
  exact r3c9Pos_recordAt_1_after_2

private def hardIcmpForP1 : IcmpError Unit :=
  mkIcmpError4 6 [10, 0, 0, 1] [10, 0, 0, 2] 12345 80 syn1Tx.seg.header.seq |>
    fun e => { e with control := { e.control with bytes := [3, 3, 0, 0, 0, 0, 0, 0] } }

private def hardIcmpTag : Tagged Unit := ⟨some p1, none, .entry (.icmp 5 hardIcmpForP1)⟩

private def hardIcmpActiveClose : HostEv Unit :=
  .conn 1 ⟨some p1, none, .entry (.wire (.closed 5 (.hardIcmp false)))⟩

theorem active_opening_hard_icmp_closes_without_reset :
    let c : Inc Unit := ⟨⟨.fresh, exWireAgreed, [],
      [(evOpenActive p1 1).ev, evSyn1.ev, hardIcmpTag.ev]⟩, p1⟩
    EvOk (fun n => if n = 1 then [c] else []) ((r3c9PosLog.take 2) ++ [.conn 1 hardIcmpTag])
      hardIcmpActiveClose ∧
    nextStart { c.toConn with own := c.own ++ [.entry (.wire (.closed 5 (.hardIcmp false)))] } =
      .fresh := by
  dsimp only
  constructor
  · refine ⟨hardIcmpTag, hardIcmpForP1, _, _, rfl, rfl, rfl, rfl, ?_,
      ?_, Or.inr (by decide), ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · change CloseOk exWireAgreed [.sent syn1Tx] 5 (.hardIcmp false)
      exact Or.inl (phase_sent_syn _ _ (by decide +kernel))
  · rfl

theorem opening_hard_icmp_close_rejects_missing_error (cs : Nat → List (Inc Unit)) :
    ¬ EvOk cs (r3c9PosLog.take 2) hardIcmpActiveClose := by
  rintro ⟨tag, e, _, _, previous, event, _⟩
  have syn : (subLog 1 (r3c9PosLog.take 2)).getLast? = some evSyn1 := rfl
  have same := Option.some.inj (syn.symm.trans previous)
  rw [← same] at event
  cases event

theorem hard_icmp_close_rejects_established {a : Agreed} {p : List Event} {t : Nat}
    {passive : Bool} (state : phase a p = .synchronized) :
    ¬ CloseOk a p t (.hardIcmp passive) := by
  simp [CloseOk, state]

/-- `M6` negative witness (1): an ICMP error quoting `p2`'s ports delivered to
record `1` (which holds TCB `p1`) violates `HostForm.EvOk` — BOTH with
`x.pair = some p1` AND with `x.pair = none`. -/
theorem m6_neg_icmp_wrong_ports_violates_evOk :
    ¬ EvOk r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpForP2)⟩) ∧
    ¬ EvOk r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨none, none, .entry (.icmp 5 icmpForP2)⟩) := by
  have hq : icmpQuotedPair icmpForP2 = some p2 := by decide +kernel
  constructor
  · rintro ⟨p, -, hp, hholds, -⟩
    rw [hq, Option.some.injEq] at hp
    subst hp
    have h1 := r3c9Pos_recordAt_1_after_2
    simp only [Holds, h1, List.cons.injEq, and_true] at hholds
    exact p1_ne_p2 hholds
  · rintro ⟨p, -, hp, hholds, -⟩
    rw [hq, Option.some.injEq] at hp
    subst hp
    have h1 := r3c9Pos_recordAt_1_after_2
    simp only [Holds, h1, List.cons.injEq, and_true] at hholds
    exact p1_ne_p2 hholds

/-- `M6` negative witness (2): an ICMP error quoting mismatched IP addresses
(`addr2 → addr1` instead of `addr1 → addr2`) delivered to record `1` violates
`HostForm.EvOk`. -/
theorem m6_neg_icmp_wrong_ip_violates_evOk :
    ¬ EvOk r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpWrongIp)⟩) := by
  have hq : icmpQuotedPair icmpWrongIp = some ⟨⟨addr2, 12345⟩, ⟨addr1, 80⟩⟩ := by decide +kernel
  rintro ⟨p, -, hp, hholds, -⟩
  rw [hq, Option.some.injEq] at hp
  subst hp
  have h1 := r3c9Pos_recordAt_1_after_2
  simp only [Holds, h1, List.cons.injEq, and_true] at hholds
  have hne : p1 ≠ ⟨⟨addr2, 12345⟩, ⟨addr1, 80⟩⟩ := by decide
  exact hne hholds

/-- `M6` negative witness (3): an ICMP error quoting non-TCP protocol (`17`, UDP)
delivered to record `1` violates `HostForm.EvOk`. -/
theorem m6_neg_icmp_wrong_proto_violates_evOk :
    ¬ EvOk r3c9PosCs (r3c9PosLog.take 2)
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpWrongProto)⟩) := by
  rintro ⟨_, hproto, -, -, -⟩
  exact absurd hproto (by decide)

/-- `M6` negative witness (4): an ICMP error delivered to a record holding no live
TCB violates `HostForm.EvOk`. -/
theorem m6_neg_icmp_no_live_tcb_violates_evOk :
    ¬ EvOk (fun _ => ([] : List (Inc Unit))) []
        (.conn 1 ⟨some p1, none, .entry (.icmp 5 icmpForP1)⟩) := by
  rintro ⟨_, -, -, hholds, -⟩
  simp [Holds, recordAt, stateOf, current] at hholds

/-! ## M3: RFC 9293 §3.10.7.1 / §3.6.1 MAY-2 `(c.start == .reopened)` wiring -/

private def peerSynSeg : Segment :=
  { header :=
      { srcPort := 80
        dstPort := 12345
        seq := 5000
        ack := 0
        dataOffset := 5
        reserved := 0
        flags := Flags.ofNat 2
        window := 65535
        checksum := 0
        urgent := 0 }
    options := []
    data := [] }

private def peerSynRx : Rx :=
  { t := 10
    bytes := []
    arrival := { segment := peerSynSeg }
    d :=
      { rcvNxt := 0
        rcvWnd := 65535
        inWindow := true
        tsVal := none
        invalidate := false
        verdict := .accept
        action := .process
        ceHonored := false
        queued := [] } }

private def peerSynEv : Ev Unit := .entry (.received peerSynRx recvMore1)

private def customizedSettingsLog : List (Ev Unit) :=
  ([.setNagle false, .setCubic true, .setTimestampOffer false, .setTimestampOffer true,
    .setEcnOffer true, .setR2 none, .setUserTimeout (some 17000), .setKeepAlive true 41000,
    .setReports false, .setDiffserv 10, .setTtl 51, .setAckDelay 310,
    .setChallengeLimit 7, .setChallengeInterval 0] : List UserCall).map
      (fun call => .entry (.user 2 call))

private def customizedSettings : Settings :=
  { nagle := false, cubic := true, timestamps := true, ecn := true, r2 := none,
    userTimeout := some 17000, keepAlive := (true, 41000), reports := false,
    diffserv := 10, ttl := 51, ackDelayMs := 200, challengeLimit := 7,
    challengeIntervalMs := 1 }

theorem settings_survive_reopen :
    settingsNow ecfg (entries (reopenCarried (customizedSettingsLog ++ [peerSynEv])
      peerSynRx recvMore1)) = customizedSettings := by
  decide +kernel

theorem settings_survive_restore_and_relisten :
    let later : List (Ev Unit) :=
      [.entry (.user 11 (.setTimestampOffer false)), .entry (.user 12 (.setChallengeLimit 11)),
       .entry (.refused 13 (.setChallengeLimit 17) .connectionDoesNotExist)]
    let expected := { customizedSettings with timestamps := false, challengeLimit := 11 }
    settingsNow ecfg (entries (resumeCarried (customizedSettingsLog ++ [peerSynEv]) later)) =
      expected ∧
    settingsNow ecfg (entries (listenCarried exWireAgreed
      ([.entry (.user 1 (.openPassive (some addr1)))] ++
        customizedSettingsLog ++ [peerSynEv] ++ later))) = expected := by
  decide +kernel

/-- A received FIN stays in the restored history when it was last before
the reopening SYN. A fresh reopen may not use that FIN as a clean SYN. -/
theorem restored_fin_keeps_time_wait_history :
    let fin := { peerSynRx with arrival.segment.header.flags :=
      { peerSynSeg.header.flags with syn := false, fin := true } }
    let event : Ev Unit := .entry (.received fin recvMore1)
    let resumed : Inc Unit :=
      { start := .resumed false, agreed := exWireAgreed, pair := p1,
        carried := resumeCarried [event, peerSynEv] [], own := [] }
    resumed.carried.getLast? = some event ∧
      HostCalls.Uniq.AllReopenClean [resumed] ∧
      ¬ HostCalls.Uniq.AllReopenClean [{ resumed with start := .reopened }] := by
  intro fin event resumed
  refine ⟨rfl, ?_, ?_⟩
  · intro c member x m h
    rw [List.mem_singleton] at member
    subst c
    cases h.1
  · intro clean
    have h := clean { resumed with start := .reopened } List.mem_cons_self fin recvMore1 ⟨rfl, rfl⟩
    have finSet : fin.seg.header.flags.fin = true := rfl
    rw [finSet] at h
    cases h.2

/-- `M3` negative witness: in `RfcFormTcp.form`, a fresh log `[peerSynEv]` that
processes an incoming `<SYN>` with NO prior `OPEN` is rejected for EVERY `cs` and
EVERY configuration because `Reads` passes `(c.start == .reopened) = false` to
`EndpointTrace` (triggering `SynRequiresOpenOk`). -/
theorem m3_neg_fresh_syn_without_open_not_allowed {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) :
    ¬ (TcpProtoSpec.form Unit cfgOf secret net tolPpm cfg).Allowed [peerSynEv] := by
  rintro ⟨_, ⟨c, rest, rfl, hfresh, hcar⟩, hlink, -, -, hlog, -, -, htrs⟩
  have hown : c.own = [peerSynEv] := by
    simp only [List.map_cons, List.flatten_cons] at hlog
    cases hcown : c.own with
    | nil =>
      cases rest with
      | nil => simp [hcown] at hlog
      | cons _ _ =>
        have hend : ended c.proto = true := hlink.1.1
        have hp : c.proto = [] := by simp [Conn.proto, Conn.log, hcar, hcown, entries, proj]
        rw [hp, ended_nil] at hend; cases hend
    | cons _ l =>
      rw [hcown] at hlog
      simp only [List.cons_append, List.cons.injEq] at hlog
      rcases hlog with ⟨rfl, htail⟩
      cases l with
      | nil => rfl
      | cons _ _ => simp at htail
  have htr := htrs c List.mem_cons_self
  have hsynReq : SynRequiresOpenOk c.agreed (entries c.log) c.start.isReopened :=
    htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlogc : entries c.log = [.received peerSynRx recvMore1] := by
    simp [Conn.log, hcar, hown, peerSynEv, entries]
  rw [hlogc, hfresh] at hsynReq
  have hbad := (hsynReq ([], .received peerSynRx recvMore1)
    (by simp [prefixes, prefixesAux])).1
    (phase_nil c.agreed)
    rfl
  rcases hbad with hlist | ⟨hreop, _⟩ | hact
  · simp [listening, lastCall] at hlist
  · cases hreop
  · simp [activeOpening, openedActively, lastCall] at hact

/-- `M3` positive & contrast witness: passing `c.start.isReopened` distinguishes
a `.reopened` incarnation (carrying the TIME-WAIT SYN) from a `.fresh` incarnation:
for `.reopened`, `SynRequiresOpenOk`, `connectionLive = true`, and `UserCallsStateOk`
for a subsequent `SEND` all HOLD; for `.fresh`, all three FAIL. -/
theorem m3_pos_reopened_flag_allows_syn_and_live :
    let cReopen : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], []⟩
    let cFresh : Conn Unit := ⟨.fresh, exWireAgreed, [], [peerSynEv]⟩
    (SynRequiresOpenOk cReopen.agreed (entries cReopen.log) cReopen.start.isReopened ∧
     connectionLive cReopen.agreed (entries cReopen.log) cReopen.start.isReopened = true ∧
     UserCallsStateOk cReopen.agreed
       (entries cReopen.log ++ [.user 20 (.send [1] false true)]) cReopen.start.isReopened) ∧
    (¬ SynRequiresOpenOk cFresh.agreed (entries cFresh.log) cFresh.start.isReopened ∧
     connectionLive cFresh.agreed (entries cFresh.log) cFresh.start.isReopened = false ∧
     ¬ UserCallsStateOk cFresh.agreed
       (entries cFresh.log ++ [.user 20 (.send [1] false true)]) cFresh.start.isReopened) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro pe hp
    simp only [Conn.log, peerSynEv, entries, prefixes, prefixesAux, List.append_nil,
      List.mem_singleton] at hp
    subst hp
    exact ⟨fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ _ _ => rfl⟩
  · decide +kernel
  · intro pe hp
    simp only [Conn.log, peerSynEv, entries, List.append_nil, List.cons_append, List.nil_append,
      prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro h
    have hbad := (h ([], .received peerSynRx recvMore1)
      (by simp [Conn.log, peerSynEv, entries, prefixes, prefixesAux])).1
      (by decide +kernel) rfl
    rcases hbad with h1 | ⟨h2, _⟩ | h3
    · simp [listening, lastCall] at h1
    · cases h2
    · simp [activeOpening, openedActively, lastCall] at h3
  · decide +kernel
  · intro h
    have hbad := h ([.received peerSynRx recvMore1], .user 20 (.send [1] false true))
      (by simp [Conn.log, peerSynEv, entries, prefixes, prefixesAux])
    dsimp only at hbad
    have hlive : connectionLive exWireAgreed ([.received peerSynRx recvMore1] : List (Entry Unit))
        Start.fresh.isReopened = false := by
      decide +kernel
    rw [hlive] at hbad
    exact Bool.false_ne_true hbad.1

/-- **v2.1 `Start.resumed (reopened : Bool)` Positive & Negative:** On a double
TIME-WAIT reopen where `b` itself began `.reopened` and `c` (`.reopened`) aborts
back to `b` via `.toListenTimeout`, `Follows (some b) c d` requires
`d.start = .resumed true` (`d.start.isReopened = true`, preserving
`SynRequiresOpenOk` and `connectionLive = true`), whereas `.resumed false` is
rejected by `Follows (some b) c` and fails `SynRequiresOpenOk`. -/
theorem v21_resumed_reopened_pos_neg :
    let bReop : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], [peerSynEv]⟩
    let cAborted : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], [.entry (.wire (.closed 50 .toListenTimeout))]⟩
    let dResTrue : Conn Unit := ⟨.resumed true, exWireAgreed, [peerSynEv], []⟩
    let dResFalse : Conn Unit := ⟨.resumed false, exWireAgreed, [peerSynEv], []⟩
    (Follows (some bReop) cAborted dResTrue ∧
     dResTrue.start.isReopened = true ∧
     SynRequiresOpenOk dResTrue.agreed (entries dResTrue.log) dResTrue.start.isReopened ∧
     connectionLive dResTrue.agreed (entries dResTrue.log) dResTrue.start.isReopened = true) ∧
    (¬ Follows (some bReop) cAborted dResFalse ∧
     dResFalse.start.isReopened = false ∧
     ¬ SynRequiresOpenOk dResFalse.agreed (entries dResFalse.log) dResFalse.start.isReopened) := by
  refine ⟨⟨⟨by decide +kernel, Or.inl rfl, ⟨_, rfl, rfl, rfl, rfl⟩⟩, rfl, ?_, by decide +kernel⟩,
    ⟨(fun h => by rcases h.2.1 with h1 | ⟨_, h2⟩; cases h1; cases h2), rfl, ?_⟩⟩
  · intro pe hp
    simp only [Conn.log, peerSynEv, entries, prefixes, prefixesAux, List.append_nil,
      List.mem_singleton] at hp
    subst hp
    exact ⟨fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ _ _ => rfl⟩
  · intro h
    have hbad := (h ([], .received peerSynRx recvMore1)
      (by simp [Conn.log, peerSynEv, entries, prefixes, prefixesAux])).1
      (by decide +kernel) rfl
    rcases hbad with h1 | ⟨h2, _⟩ | h3
    · simp [listening, lastCall] at h1
    · cases h2
    · simp [activeOpening, openedActively, lastCall] at h3

#print axioms v21_resumed_reopened_pos_neg

/-- **2H S2 Option A Positive & Negative:** An active OPEN record (`activeOpen = true`)
owns its 4-tuple `[p1]` in `stateOf` immediately upon `.openActive` (even while
`phase = .start` before `<SYN>` is emitted), whereas a passive OPEN record
(`listens = true`, `activeOpen = false`) holds `tcbs = []` and `listening = [aw]`
and an empty record (`k = 0`) holds `⟨[], []⟩`. -/
theorem s2_stateOf_active_open_pos_neg :
    let aw : Awaits AddressesRoutes.Address := ⟨some addr1, 12345, none⟩
    let csActive : List (Inc Unit) := [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev]⟩, p1⟩]
    let csPassive : List (Inc Unit) := [⟨⟨.fresh, exWireAgreed, [], [evOpenPassive 1]⟩, p1⟩]
    (stateOf csActive 1 none).tcbs = [p1] ∧
    (stateOf csActive 1 none).listening = [] ∧
    (stateOf csPassive 1 (some aw)).tcbs = [] ∧
    (stateOf csPassive 1 (some aw)).listening = [aw] ∧
    (stateOf csActive 0 none).tcbs = [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

#print axioms s2_stateOf_active_open_pos_neg

/-! ## v2.2 `unique_listen` Option (a) Positive & Negative Witnesses -/

private def awPort12345Local : Awaits AddressesRoutes.Address := ⟨some addr1, 12345, none⟩
private def awPort12345Any : Awaits AddressesRoutes.Address := ⟨none, 12345, none⟩

private def evOpenPassiveTag (addr : Option AddressesRoutes.Address) (t : Nat) : Tagged Unit :=
  ⟨none, some (.passive ⟨addr, 12345, none⟩), .entry (.user t (.openPassive addr))⟩

private def evSynRecvPeerTag : Tagged Unit := ⟨some p1, none, peerSynEv⟩
private def evToListenTimeoutTag (t : Nat) : Tagged Unit :=
  ⟨some p1, none, .entry (.wire (.closed t .toListenTimeout))⟩

private def incPassiveSynRecvTimeout : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [],
    [ (evOpenPassiveTag (some addr1) 10).ev
    , peerSynEv
    , .entry (.wire (.closed 50 .toListenTimeout)) ]⟩, p1⟩

theorem passive_hard_icmp_close_keeps_listener_collision_rule :
    let c : Conn Unit :=
      { incPassiveSynRecvTimeout.toConn with
        own := incPassiveSynRecvTimeout.own.dropLast ++ [.entry (.wire (.closed 50 (.hardIcmp true)))] }
    nextStart c = .listen ∧ nextStart c none true = .fresh := by
  exact ⟨rfl, rfl⟩

private def incListenReturn : Inc Unit :=
  ⟨⟨.listen, exWireAgreed,
    listenCarried exWireAgreed incPassiveSynRecvTimeout.log, []⟩, p1⟩

private def incFreshAfterBlocked : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], []⟩, p1⟩

private def incOtherListener : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], [(evOpenPassiveTag none 20).ev]⟩, p2⟩

/-- **v2.2 `unique_listen` Positive (1 — return to LISTEN when unblocked):**
When passive `SYN-RECEIVED` record `1` ends with `.toListenTimeout` and no other
record listens on an overlapping bound of port 12345, `Follows` and `ToListenOk`
require/accept returning to `.listen` (and reject closing to `.fresh` or `none`). -/
theorem v22_unique_listen_pos_return_to_listen :
    let log : List (HostEv Unit) :=
      [ .conn 1 (evOpenPassiveTag (some addr1) 10)
      , .conn 1 evSynRecvPeerTag
      , .conn 1 (evToListenTimeoutTag 50) ]
    let cs : Nat → List (Inc Unit) := fun nm =>
      if nm = 1 then [incPassiveSynRecvTimeout, incListenReturn] else []
    Follows none incPassiveSynRecvTimeout.toConn incListenReturn.toConn ∧
    ToListenOk log cs ∧
    ¬ ToListenOk log (fun nm => if nm = 1 then [incPassiveSynRecvTimeout] else []) ∧
    ¬ ToListenOk log (fun nm => if nm = 1 then [incPassiveSynRecvTimeout, incFreshAfterBlocked] else []) := by
  intro log cs
  have hend : ended incPassiveSynRecvTimeout.proto = true := by decide +kernel
  have hns : nextStart incPassiveSynRecvTimeout.toConn = .listen := by decide +kernel
  have hpre : hostPrefixAt 1 log 3 =
      [.conn 1 (evOpenPassiveTag (some addr1) 10), .conn 1 evSynRecvPeerTag] := rfl
  have hno_other : ∀ cs' : Nat → List (Inc Unit),
      ¬ otherListenerAt cs' (hostPrefixAt 1 log 3) 1 awPort12345Local := by
    intro cs' ⟨nm', hnm', hne, _⟩
    rw [hpre] at hnm'
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hnm'
    rcases hnm' with rfl | rfl <;> exact hne rfl
  refine ⟨⟨hend, Or.inl hns.symm, rfl⟩, ?_, ?_, ?_⟩
  · intro nm hnm idx c hget hc_end hc_ns
    simp only [log, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl
    all_goals
      simp only [cs, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        have hk : (([incPassiveSynRecvTimeout, incListenReturn] : List (Inc Unit)).take 1).foldl
            (fun acc x => acc + x.own.length) 0 = 3 := rfl
        have haw_rfl : awaitsAt 1 (hostPrefixAt 1 log 3) = some awPort12345Local := rfl
        rw [hk]
        refine ⟨⟨fun h => (by cases h), fun ⟨aw, haw, hoth⟩ => (by
          rw [haw_rfl] at haw; cases haw; exact False.elim (hno_other cs hoth))⟩,
          ⟨fun _ ⟨aw, haw, hoth⟩ => (by
            rw [haw_rfl] at haw; cases haw; exact hno_other cs hoth),
           fun _ => rfl⟩⟩
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have : ended incListenReturn.proto = false := by decide +kernel
        rw [this] at hc_end; cases hc_end
      | idx + 2 => simp at hget
  · intro h
    have h0 := h 1 (by simp [log, names]) 0 incPassiveSynRecvTimeout rfl hend hns
    simp only [↓reduceIte] at h0
    have hk : (([incPassiveSynRecvTimeout] : List (Inc Unit)).take 1).foldl
        (fun acc x => acc + x.own.length) 0 = 3 := rfl
    rw [hk] at h0
    obtain ⟨aw, haw, hoth⟩ := h0
    have haw_rfl : awaitsAt 1 (hostPrefixAt 1 log 3) = some awPort12345Local := rfl
    rw [haw_rfl] at haw; cases haw
    exact hno_other _ hoth
  · intro h
    have h0 := h 1 (by simp [log, names]) 0 incPassiveSynRecvTimeout rfl hend hns
    simp only [↓reduceIte] at h0
    have hk : (([incPassiveSynRecvTimeout, incFreshAfterBlocked] : List (Inc Unit)).take 1).foldl
        (fun acc x => acc + x.own.length) 0 = 3 := rfl
    rw [hk] at h0
    obtain ⟨aw, haw, hoth⟩ := h0.1.mp rfl
    have haw_rfl : awaitsAt 1 (hostPrefixAt 1 log 3) = some awPort12345Local := rfl
    rw [haw_rfl] at haw; cases haw
    exact hno_other _ hoth

/-- **v2.2 `unique_listen` Positive (2 — close to `.fresh` / ended when blocked):**
When passive `SYN-RECEIVED` record `1` ends with `.toListenTimeout` while record `2`
already listens on wildcard port `12345` (`awaitsOverlap awPort12345Any awPort12345Local = true`),
`Follows` and `ToListenOk` accept closing (no `.listen` successor, or `.fresh` successor)
and reject returning to `.listen`. -/
theorem v22_unique_listen_pos_close_when_blocked :
    let log : List (HostEv Unit) :=
      [ .conn 1 (evOpenPassiveTag (some addr1) 10)
      , .conn 1 evSynRecvPeerTag
      , .conn 2 (evOpenPassiveTag none 20)
      , .conn 1 (evToListenTimeoutTag 50) ]
    let csClose : Nat → List (Inc Unit) := fun nm =>
      if nm = 1 then [incPassiveSynRecvTimeout]
      else if nm = 2 then [incOtherListener]
      else []
    let csFresh : Nat → List (Inc Unit) := fun nm =>
      if nm = 1 then [incPassiveSynRecvTimeout, incFreshAfterBlocked]
      else if nm = 2 then [incOtherListener]
      else []
    let csListen : Nat → List (Inc Unit) := fun nm =>
      if nm = 1 then [incPassiveSynRecvTimeout, incListenReturn]
      else if nm = 2 then [incOtherListener]
      else []
    awaitsOverlap awPort12345Any awPort12345Local = true ∧
    Follows none incPassiveSynRecvTimeout.toConn incFreshAfterBlocked.toConn ∧
    ToListenOk log csClose ∧
    ToListenOk log csFresh ∧
    ¬ ToListenOk log csListen := by
  intro log csClose csFresh csListen
  have hend : ended incPassiveSynRecvTimeout.proto = true := by decide +kernel
  have hns : nextStart incPassiveSynRecvTimeout.toConn = .listen := by decide +kernel
  have hpre : hostPrefixAt 1 log 3 =
      [ .conn 1 (evOpenPassiveTag (some addr1) 10)
      , .conn 1 evSynRecvPeerTag
      , .conn 2 (evOpenPassiveTag none 20) ] := rfl
  have hblk : ∀ cs' : Nat → List (Inc Unit), cs' 2 = [incOtherListener] →
      ∃ aw, awaitsAt 1 (hostPrefixAt 1 log 3) = some aw ∧
        otherListenerAt cs' (hostPrefixAt 1 log 3) 1 aw := by
    intro cs' h2
    refine ⟨awPort12345Local, rfl, 2, by simp [hpre, names], by decide, awPort12345Any, ?_, rfl⟩
    have hrec2 : (recordAt cs' (hostPrefixAt 1 log 3) 2).listening = [awPort12345Any] := by
      unfold recordAt
      rw [h2, hpre]
      rfl
    rw [hrec2]; exact List.mem_cons_self
  have hnot_end2 : ended incOtherListener.proto = false := rfl
  refine ⟨rfl, ⟨hend, Or.inr ⟨hns, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · intro nm hnm idx c hget hc_end hc_ns
    simp only [log, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · simp only [csClose, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact hblk csClose rfl
      | idx + 1 => simp at hget
    · simp only [csClose, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact hblk csClose rfl
      | idx + 1 => simp at hget
    · simp only [csClose, show ¬ (2 = 1) by decide, ↓reduceIte] at hget
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [hnot_end2] at hc_end; cases hc_end
      | idx + 1 => simp at hget
    · simp only [csClose, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        exact hblk csClose rfl
      | idx + 1 => simp at hget
  · intro nm hnm idx c hget hc_end hc_ns
    simp only [log, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · simp only [csFresh, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        have hbl := hblk csFresh rfl
        exact ⟨⟨fun _ => hbl, fun _ => rfl⟩, ⟨fun h => (by cases h), fun h => absurd hbl h⟩⟩
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        cases hc_end
      | idx + 2 => simp at hget
    · simp only [csFresh, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        have hbl := hblk csFresh rfl
        exact ⟨⟨fun _ => hbl, fun _ => rfl⟩, ⟨fun h => (by cases h), fun h => absurd hbl h⟩⟩
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        cases hc_end
      | idx + 2 => simp at hget
    · simp only [csFresh, show ¬ (2 = 1) by decide, ↓reduceIte] at hget
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        rw [hnot_end2] at hc_end; cases hc_end
      | idx + 1 => simp at hget
    · simp only [csFresh, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        have hbl := hblk csFresh rfl
        exact ⟨⟨fun _ => hbl, fun _ => rfl⟩, ⟨fun h => (by cases h), fun h => absurd hbl h⟩⟩
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        cases hc_end
      | idx + 2 => simp at hget
  · intro h
    have h0 := h 1 (by simp [log, names]) 0 incPassiveSynRecvTimeout rfl hend hns
    exact h0.2.mp rfl (hblk csListen rfl)

/-- **v2.2 `unique_listen` Negative (3 — two overlapping LISTEN rows rejected):**
Two distinct records (`nm = 1 ≠ 2`) simultaneously listening on overlapping bounds
(`some addr1` and `none` on port `12345`) violate `HostRules` (listener uniqueness)
and therefore `¬ (HostForm.form ...).Allowed` for EVERY `cs`. -/
theorem v22_unique_listen_neg_two_overlapping_listeners :
    let log : List (HostEv Unit) :=
      [ .conn 1 (evOpenPassiveTag (some addr1) 10)
      , .conn 2 (evOpenPassiveTag none 20) ]
    ¬ (HostForm.form Unit exWireCfgOf 0 0 ecfg).Allowed log := by
  intro log
  rintro ⟨cs, hrecs, hrules⟩
  have hlistUniq := hrules.2.2.2.2.1
  have hmem_listen : ∀ (nm : Nat) (addr : Option AddressesRoutes.Address) (t : Nat),
      subLog nm log = [evOpenPassiveTag addr t] →
      RecReads exWireCfgOf 0 0 ecfg [evOpenPassiveTag addr t] (cs nm) →
      (⟨addr, 12345, none⟩ : Awaits AddressesRoutes.Address) ∈
        (recordAt cs (log.take 2) nm).listening := by
    intro nm addr t hsub hrr
    rcases hrr with ⟨⟨c0, rest, hcs, hst, hcar⟩, hlink, -, -, -, hflat, -, -, -⟩
    have htk : log.take 2 = log := rfl
    rw [htk]
    unfold recordAt
    rw [hsub]
    have haw : awaitsAt nm log = some ⟨addr, 12345, none⟩ := by
      unfold awaitsAt; rw [hsub]; rfl
    rw [haw, hcs]
    simp only [List.length_singleton]
    have hown0 : c0.own = [(evOpenPassiveTag addr t).ev] := by
      rw [hcs] at hflat
      simp only [List.map_cons, List.map_nil, List.flatten_cons] at hflat
      cases hco : c0.own with
      | nil =>
        cases rest with
        | nil => simp [hco] at hflat
        | cons d r =>
          rw [hcs] at hlink
          have hend0 : ended c0.proto = true := hlink.1.1
          have hp0 : c0.proto = [] := by unfold Conn.proto Conn.log; rw [hcar, hco]; rfl
          rw [hp0] at hend0; cases hend0
      | cons e0 tail =>
        rw [hco] at hflat
        simp only [List.cons_append, List.cons.injEq] at hflat
        rcases hflat with ⟨rfl, hrest_eq⟩
        cases tail with
        | nil => rfl
        | cons _ _ => simp at hrest_eq
    have hrest_nil : rest = [] := by
      cases rest with
      | nil => rfl
      | cons d r =>
        rw [hcs] at hlink
        have hend0 : ended c0.proto = true := hlink.1.1
        have hp0 : c0.proto = [] := by
          unfold Conn.proto Conn.log
          rw [hcar, hown0]
          rfl
        rw [hp0] at hend0; cases hend0
    subst hrest_nil
    have hcur : current [c0] 1 = some (c0, c0.carried ++ [(evOpenPassiveTag addr t).ev]) := by
      unfold current
      rw [show c0.toConn.own = [(evOpenPassiveTag addr t).ev] from hown0]
      rfl
    unfold stateOf
    rw [hcur, hcar]
    dsimp only
    have hp0 : proj (entries ([] ++ [(evOpenPassiveTag addr t).ev])) = [] := rfl
    have hl0 : listens ([] ++ [(evOpenPassiveTag addr t).ev]) = true := rfl
    rw [hp0, hl0]
    exact List.mem_cons_self
  have h1 : awPort12345Local ∈ (recordAt cs (log.take 2) 1).listening :=
    hmem_listen 1 (some addr1) 10 rfl (hrecs 1 (by simp [log, names]))
  have h2 : awPort12345Any ∈ (recordAt cs (log.take 2) 2).listening :=
    hmem_listen 2 none 20 rfl (hrecs 2 (by simp [log, names]))
  have hov := hlistUniq 2 1 2 awPort12345Local awPort12345Any (by decide) h1 h2
  cases hov

#print axioms v22_unique_listen_pos_return_to_listen
#print axioms v22_unique_listen_pos_close_when_blocked
#print axioms v22_unique_listen_neg_two_overlapping_listeners
#print axioms r3c9_pos_two_connections_allowed
#print axioms r3c9_neg_duplicate_four_tuple_not_allowed
#print axioms r3c9_neg_openActive_collision_not_allowed
#print axioms r3c9_m1_neg_openActive_pair_none_violates_hostRules
#print axioms r3c9_m1_neg_openActive_pair_none_not_allowed
#print axioms r3m5_pos_two_inc_allowed
#print axioms r3m5_neg_two_inc_only_pairwise_fails
#print axioms r3m5_neg_host_decreasing_timestamps_not_allowed
#print axioms r3m5_pos_closed_localAddress_evOk
#print axioms r3m5_pos_discarded_localAddress_evOk
#print axioms r3m5_pos_hostRules_monotonic_and_localAddress
#print axioms r3m5_neg_closed_localAddress_mismatch_violates_evOk
#print axioms r3m5_neg_discarded_localAddress_mismatch_violates_evOk
#print axioms m6_pos_icmp_demux_evOk
#print axioms m6_neg_icmp_wrong_ports_violates_evOk
#print axioms m6_neg_icmp_wrong_ip_violates_evOk
#print axioms m6_neg_icmp_wrong_proto_violates_evOk
#print axioms m6_neg_icmp_no_live_tcb_violates_evOk
#print axioms m3_neg_fresh_syn_without_open_not_allowed
#print axioms m3_pos_reopened_flag_allows_syn_and_live

end R3Witnesses
end TcpProtoSpec
