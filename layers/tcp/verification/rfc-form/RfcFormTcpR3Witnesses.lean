import RfcFormTcpHost
import RfcFormTcpUniq
import TcpProtoSpec.R1R2TimeWaitWitnesses

/-! # TCP `rfc-form` positive and negative witnesses

Self-contained positive and negative witnesses exercising the whole-host and
cross-incarnation TCP specification obligations in `RfcFormTcp` and
`RfcFormTcpHost`:

1. `HostForm.HostRules` (4-tuple uniqueness across distinct live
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
   - Negative (3): record `nm = 2` issuing `.openActive` for `p1` with
     `x.pair = none` while `nm = 1` holds a live TCB for `p1` STILL fails both
     `HostRules` and `(HostForm.form ...).Allowed` (for ALL `cs`).

2. Timestamps across incarnations (genuine two-incarnation logs where incarnation 1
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
    refine ⟨?_, ?_, ?_⟩
    · intro j _ _ hj _ _ _ hout
      match j with
      | 0 | j + 2 => simp [tr] at hj
      | 1 =>
        have hp0 : proj (tr.take 1) = [] := rfl
        simp [hp0, sndState_nil, SndState.init, outstanding] at hout
    · intro i _ hi
      match i with
      | 0 | 1 | i + 2 => simp [tr] at hi
    · -- No <SYN,ACK> is owed, so the <SYN> is no held-retry ACK.
      intro pe hp; rw [hpref] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · trivial
      · intro form
        have quiet : retryAckForm exWireAgreed
            (proj ([.user tOpen (.openActive (some addr1) false none)] : List (Entry Unit))) tx.seg
            (owedReplies exWireAgreed
              (proj ([.user tOpen (.openActive (some addr1) false none)] : List (Entry Unit)))) = false :=
          rfl
        exact (Bool.false_ne_true (quiet.symm.trans form)).elim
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
  · refine ⟨?_, ?_, ?_, ?_⟩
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
    · intro _ _ _ pe hp
      rw [hpref] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · trivial
      · rw [exWireCfgOf_zero]; exact hisn
    · intro i at_ expiry
      have member := List.mem_of_getElem? expiry
      simp [tr] at member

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
            fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun pe hp => by
              rw [hpref] at hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> trivial⟩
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
                rcases hc with h | h | h <;> cases h⟩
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
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨fun j _ _ hj => by match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj,
        fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
    · exact fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
    · intro _ _ _ pe hp
      rw [hpref] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> trivial
    · intro i at_ expiry
      have member := List.mem_of_getElem? expiry
      simp [tr] at member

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
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun pe hp => by rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial⟩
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
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ⟨fun j _ _ hj => by match j with | 0 | j + 1 => simp [tr] at hj,
        fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
    · exact fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi
    · intro _ _ _ pe hp
      rw [hpref] at hp
      simp only [List.mem_singleton] at hp
      subst hp
      trivial
    · intro i at_ expiry
      have member := List.mem_of_getElem? expiry
      simp [tr] at member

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
    {cs : List (Inc Unit)} {s : Inc Unit → Nat → List (Option Bool)} {h₀ : Inc Unit → Bool}
    (hrr : RecReads cfgOf secret tolPpm cfg [xOpen, xSyn] cs s h₀)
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
    {t : Nat} {cs : List (Inc Unit)} {s : Inc Unit → Nat → List (Option Bool)} {h₀ : Inc Unit → Bool}
    (hrr : RecReads cfgOf secret tolPpm cfg [evOpenActiveNone p1 t] cs s h₀) :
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
  have hopenOk : OpenOk net (entries c.log) := htr.open_ok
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

/-! ## 4-tuple uniqueness & `.openActive` collision (including `x.pair = none`) -/

/-- Positive witness log: record `1` opens and sends `<SYN>` for `p1`,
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

/-- Positive witness: two distinct live records (`nm = 1`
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
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 1)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_1)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 1)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_1)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 2)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_2)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
    · refine recReads_replace_handedOff (h₁ := fun _ => false) (fun _ _ _ => rfl)
        ((recReads_iff_of_all_none (s := hostStaleOffer r3c9PosLog r3c9PosCs 2)
          fun c hc i x m hget _ => ?_).mpr r3c9Pos_recReads_2)
      simp only [r3c9PosCs, List.mem_singleton] at hc; subst hc
      match i with | 0 | 1 | i + 2 => cases hget
  · -- HostRules
    refine ⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?toListen, ?times, ?handOff,
      ?cookieOpens⟩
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
    · intro i nm x t hi hev
      match i with
      | 0 | 1 | 2 | 3 =>
        simp [r3c9PosLog] at hi; rcases hi with ⟨-, rfl⟩
        simp [evOpenActive, evSyn1, evSyn2] at hev
      | i + 4 => simp [r3c9PosLog] at hi
    · refine (cookieOpensOk_none_iff _ _).mpr ?_
      intro i nm x e hi hev
      match i with
      | 0 | 1 | 2 | 3 =>
        simp [r3c9PosLog] at hi; rcases hi with ⟨-, rfl⟩
        simp [evOpenActive, evSyn1, evSyn2] at hev
      | i + 4 => simp [r3c9PosLog] at hi
  · rw [r3c9Pos_recordAt_1_after_2]; exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_1_after_4]; exact List.mem_singleton.mpr rfl
  · rw [r3c9Pos_recordAt_2_after_4]; exact List.mem_singleton.mpr rfl

/-- Negative witness (1): two distinct records (`nm = 1` and `nm = 2`)
each starting with `.openActive` and sending `<SYN>` for the identical 4-tuple `p1`. -/
private def r3c9NegDupLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p1 2)
  , .conn 2 evSyn1At2 ]

/-- Negative witness 1: two distinct records (`1 ≠ 2`)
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

/-- Negative witness (2): record `2` issues `.openActive` for `p1`
(with `x.pair = some p1`) while record `1` already holds a live TCB for `p1`. -/
private def r3c9NegOpenLog : List (HostEv Unit) :=
  [ .conn 1 (evOpenActive p1 1)
  , .conn 1 evSyn1
  , .conn 2 (evOpenActive p1 2) ]

/-- Negative witness 2: record `2` issuing `.openActive`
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

/-! ## (`m9` upgraded): Cross-incarnation timestamp monotonicity & `localAddress` consistency -/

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

/-- Positive witness: genuine two-incarnation log with
non-decreasing timestamps (`t = 100` then `t = 150`) satisfies FULL
`(TcpProtoSpec.form ...).Allowed`. -/
theorem r3m5_pos_two_inc_allowed :
    (TcpProtoSpec.form Unit exWireCfgOf 0 net12 0 ecfg).Allowed
      (passiveClosedEvs 100 ++ [evOpenPassive 150]) := by
  obtain ⟨hfirst, hlink, hreop, hlast, hlog, hok, htr⟩ := r3m5_two_inc_non_time_clauses 150
  refine ⟨[inc1At100, inc2At150], hfirst, hlink, hreop, fun c hc hend => Or.inl (hlast c hc hend), hlog, ?_, hok,
    fun c hc => ((endpointTrace_iff_untimed_and_ackDeadlines exWireCfgOf 0 net12 0 ecfg c.agreed
      (entries c.log) c.start.isReopened).mp (htr c hc)).1.withCookie _⟩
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

/-- Negative witness part 1: the genuine two-incarnation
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

/-- Negative witness: decreasing timestamps across incarnations
on a host record violate `(HostForm.form ...).Allowed` for EVERY `cs`. -/
private def r3m5NegTimeHostLog : List (HostEv Unit) :=
  (passiveClosedEvs 100 ++ [evOpenPassive 50]).map fun e => .conn 1 ⟨some p1, none, e⟩

theorem r3m5_neg_host_decreasing_timestamps_not_allowed :
    ¬ (HostForm.form Unit exWireCfgOf 0 0 ecfg).Allowed r3m5NegTimeHostLog := by
  rintro ⟨_, -, hrules⟩
  have hpw := hrules.2.2.2.2.2.1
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

/-- Positive witness (`.closed` event): `a.s.ip.localAddress = a.destination`
satisfies `HostForm.EvOk`. -/
theorem r3m5_pos_closed_localAddress_evOk :
    EvOk (fun _ => ([] : List (Inc Unit))) []
      (.closed 10 (mkRstArriving addr1) none) := by
  refine ⟨rfl, rstArriving_accepted addr1, trivial, ?_⟩
  refine ⟨by simp [held, names], by simp [held, names], ?_⟩
  have hrst : (mkRstArriving addr1).arrival.segment.header.flags.rst = true := by decide +kernel
  simp [ClosedOk, hrst]

/-- Positive witness (`.discarded` event): `s.ip.localAddress = dst`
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

/-- Positive witness (whole host): non-decreasing timestamps (`10 ≤ 20`) across
host events together with matching `localAddress = destination` / `dst` satisfy full
`HostForm.HostRules`. -/
theorem r3m5_pos_hostRules_monotonic_and_localAddress :
    HostRules r3m5PosHostLog (fun _ => []) := by
  refine ⟨?evok, ⟨?passive, ?refused⟩, ?uniq, ?openActive, ?toListen, ?times, ?handOff,
      ?cookieOpens⟩
  · intro i e hi
    match i with
    | 0 => simp [r3m5PosHostLog] at hi; subst hi; exact r3m5_pos_closed_localAddress_evOk
    | 1 => simp [r3m5PosHostLog] at hi; subst hi; exact r3m5_pos_discarded_localAddress_evOk
    | i + 2 => simp [r3m5PosHostLog] at hi
  · intro i _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro i _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro _ _ _ _ _ h1; simp [recordAt, stateOf, current] at h1
  · intro i _ _ _ _ _ _ _ hi; match i with | 0 | 1 | i + 2 => simp [r3m5PosHostLog] at hi
  · intro _ hnm; simp [r3m5PosHostLog, names] at hnm
  · refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ hb => by cases hb) List.Pairwise.nil)
    intro b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp [HostEv.time] at hta htb; omega
  · intro i nm x t hi hev
    match i with
    | 0 | 1 => simp [r3m5PosHostLog] at hi
    | i + 2 => simp [r3m5PosHostLog] at hi
  · refine (cookieOpensOk_none_iff _ _).mpr ?_
    intro i nm x e hi hev
    match i with
    | 0 | 1 => simp [r3m5PosHostLog] at hi
    | i + 2 => simp [r3m5PosHostLog] at hi

/-- Negative witness (`.closed` mismatch): `a.s.ip.localAddress ≠ a.destination`
violates `HostForm.EvOk`. -/
theorem r3m5_neg_closed_localAddress_mismatch_violates_evOk
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk cs pre (.closed 10 (mkRstArriving addr2) none) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

/-- Negative witness (`.discarded` mismatch): `s.ip.localAddress ≠ dst`
violates `HostForm.EvOk`. -/
theorem r3m5_neg_discarded_localAddress_mismatch_violates_evOk
    (cs : Nat → List (Inc Unit)) (pre : List (HostEv Unit)) :
    ¬ EvOk cs pre (.discarded 20 addr2 addr1 (mkDiscardSegIn addr2) .tooShort) := by
  intro h
  exact addr1_ne_addr2 h.1.symm

/-! ## RFC 9293 §3.9.2.2 MUST-54 ICMP demultiplexing in `HostForm.EvOk` -/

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

/-! ## RFC 9293 §3.10.7.1 / §3.6.1 MAY-2 `(c.start == .reopened)` wiring -/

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
        queued := []
        reopen := true } }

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
    htr.syn_requires_open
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
    exact ⟨fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ _ _ => ⟨rfl, rfl⟩⟩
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

/-- **`Start.resumed` retired / return to `LISTEN` Positive & Negative:** When `c`
(`.reopened`) aborts back via `.toListenTimeout`, `Follows (some b) c d` accepts
`d.start = .listen` with `listenCarried c.agreed c.log`, whereas `Follows`
rejects `.resumed _` and `.resumed false` also fails `SynRequiresOpenOk`. -/
theorem v21_resumed_reopened_pos_neg :
    let bReop : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], [peerSynEv]⟩
    let cAborted : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], [.entry (.wire (.closed 50 .toListenTimeout))]⟩
    let dListen : Conn Unit := ⟨.listen, exWireAgreed, listenCarried exWireAgreed cAborted.log, []⟩
    let dResTrue : Conn Unit := ⟨.resumed true, exWireAgreed, [peerSynEv], []⟩
    let dResFalse : Conn Unit := ⟨.resumed false, exWireAgreed, [peerSynEv], []⟩
    Follows (some bReop) cAborted dListen ∧
     (¬ Follows (some bReop) cAborted dResTrue) ∧
     (¬ Follows (some bReop) cAborted dResFalse ∧
      dResFalse.start.isReopened = false ∧
      ¬ SynRequiresOpenOk dResFalse.agreed (entries dResFalse.log) dResFalse.start.isReopened) := by
  refine ⟨⟨by decide +kernel, Or.inl rfl, rfl⟩,
    (fun h => h.2.2),
    ⟨(fun h => h.2.2), rfl, ?_⟩⟩
  intro h
  have hbad := (h ([], .received peerSynRx recvMore1)
    (by simp [Conn.log, peerSynEv, entries, prefixes, prefixesAux])).1
    (by decide +kernel) rfl
  rcases hbad with h1 | ⟨h2, _⟩ | h3
  · simp [listening, lastCall] at h1
  · cases h2
  · simp [activeOpening, openedActively, lastCall] at h3

#print axioms v21_resumed_reopened_pos_neg

/-- **Option A Positive & Negative:** An active OPEN record (`activeOpen = true`)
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

/-! ## Return to LISTEN beside another listener -/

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

/-- A passive incarnation ended by a hard ICMP error starts the next one in LISTEN. -/
theorem passive_hard_icmp_close_returns_to_listen :
    let c : Conn Unit :=
      { incPassiveSynRecvTimeout.toConn with
        own := incPassiveSynRecvTimeout.own.dropLast ++ [.entry (.wire (.closed 50 (.hardIcmp true)))] }
    nextStart c = .listen := by
  exact rfl

private def incListenReturn : Inc Unit :=
  ⟨⟨.listen, exWireAgreed,
    listenCarried exWireAgreed incPassiveSynRecvTimeout.log, []⟩, p1⟩

private def incFreshAfter : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], []⟩, p1⟩

private def incOtherListener : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], [(evOpenPassiveTag none 20).ev]⟩, p2⟩

/-- **Return to LISTEN beside another listener:** passive `SYN-RECEIVED`
record `1` ends with `.toListenTimeout` while record `2` listens on port 12345
of every address. `ToListenOk` takes record `1` back to LISTEN, and rejects
closing it instead (no next incarnation, or one that starts afresh). -/
theorem toListen_returns_beside_another_listener :
    let log : List (HostEv Unit) :=
      [ .conn 1 (evOpenPassiveTag (some addr1) 10)
      , .conn 1 evSynRecvPeerTag
      , .conn 2 (evOpenPassiveTag none 20)
      , .conn 1 (evToListenTimeoutTag 50) ]
    let other : List (Inc Unit) → Nat → List (Inc Unit) := fun one n =>
      if n = 1 then one else if n = 2 then [incOtherListener] else []
    Follows none incPassiveSynRecvTimeout.toConn incListenReturn.toConn ∧
    ToListenOk log (other [incPassiveSynRecvTimeout, incListenReturn]) ∧
    ¬ ToListenOk log (other [incPassiveSynRecvTimeout]) ∧
    ¬ ToListenOk log (other [incPassiveSynRecvTimeout, incFreshAfter]) := by
  intro log other
  have hend : ended incPassiveSynRecvTimeout.proto = true := by decide +kernel
  have hns : nextStart incPassiveSynRecvTimeout.toConn = .listen := by decide +kernel
  have hnot_end2 : ended incOtherListener.proto = false := rfl
  have hnot_endL : ended incListenReturn.proto = false := by decide +kernel
  refine ⟨⟨hend, Or.inl hns.symm, rfl⟩, ?_, ?_, ?_⟩
  · intro nm hnm idx c hget hc_end hc_ns
    simp only [log, names, List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    all_goals
      simp only [other, show ¬ (2 = 1) by decide, ↓reduceIte] at hget ⊢
      match idx with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        first
          | exact ⟨incListenReturn, rfl, rfl⟩
          | (rw [hnot_end2] at hc_end; cases hc_end)
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
        first
          | (subst hget; rw [hnot_endL] at hc_end; cases hc_end)
          | simp at hget
      | idx + 2 => simp at hget
  · intro h
    obtain ⟨d, hd, -⟩ := h 1 (by simp [log, names]) 0 incPassiveSynRecvTimeout rfl hend hns
    simp [other] at hd
  · intro h
    obtain ⟨d, hd, hs⟩ := h 1 (by simp [log, names]) 0 incPassiveSynRecvTimeout rfl hend hns
    simp only [other, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hd
    subst hd; cases hs

#print axioms passive_hard_icmp_close_returns_to_listen
#print axioms toListen_returns_beside_another_listener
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

/-! ## Host TIME-WAIT stale SYN and matching listener Timestamps offer -/

private def withOffer (x : Rx) (offer : Bool) : Rx :=
  { x with d := { x.d with timestampOffer := offer } }

private def listenerEvs (t : Nat) (offer : Bool) : List (Ev Unit) :=
  [(evOpenPassiveTag (some addr1) t).ev, .entry (.user t (.setTimestampOffer offer))]

private def listenerInc (t : Nat) (offer : Bool) : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], listenerEvs t offer⟩, p1⟩

private def twDropInc (rowOffer dropOffer : Bool) (syn : Rx) : Inc Unit :=
  let preEntries : List (Entry Unit) :=
    .user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr
  let evs : List (Ev Unit) :=
    (preEntries ++ [Entry.received (withOffer syn dropOffer) recvMore1]).map Ev.entry
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [], evs⟩, p1⟩

private def twHostLog (listener0 : Option Bool) (listener2 : Option Bool)
    (rowOffer dropOffer : Bool) (syn : Rx) : List (HostEv Unit) :=
  let l0 := match listener0 with
    | some o =>
      [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
      , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer o))⟩ ]
    | none => []
  let l2 := match listener2 with
    | some o =>
      [ HostEv.conn 2 (evOpenPassiveTag (some addr1) 0)
      , HostEv.conn 2 ⟨none, none, .entry (.user 0 (.setTimestampOffer o))⟩ ]
    | none => []
  let tw := (twDropInc rowOffer dropOffer syn).own.map fun e => HostEv.conn 1 ⟨some p1, none, e⟩
  l0 ++ l2 ++ tw

private def twHostCs (listener0 : Option Bool) (listener2 : Option Bool)
    (rowOffer dropOffer : Bool) (syn : Rx) : Nat → List (Inc Unit)
  | 0 => match listener0 with | some o => [listenerInc 0 o] | none => []
  | 1 => [twDropInc rowOffer dropOffer syn]
  | 2 => match listener2 with | some o => [listenerInc 0 o] | none => []
  | _ => []

private theorem incPriorLens_singleton_self {M : Type} (x : Inc M) :
    incPriorLens [x] x = [0] := by
  simp [incPriorLens, incPriorLens.go]

private theorem awaits_listener_takes_p1 :
    decide ((⟨some addr1, 12345, none⟩ : Awaits AddressesRoutes.Address).takes p1) = true :=
  decide_eq_true ⟨rfl, fun _ h => (Option.some.inj h).symm, fun _ h => by cases h⟩

private theorem entries_map_entry {M : Type} (xs : List (Entry M)) :
    entries (xs.map Ev.entry) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [entries, ih]

private theorem proj_setTs_cons {M : Type} (t : Nat) (b : Bool) (xs : List (Entry M)) :
    proj (.user t (.setTimestampOffer b) :: xs) = proj xs := rfl

private theorem tw_recAt_1_not_listening (o0 o2 : Option Bool) (rowOffer dropOffer : Bool) (syn : Rx)
    (hpre : List (HostEv Unit))
    (hsub : (subLog 1 hpre).length = 8) :
    (recordAt (twHostCs o0 o2 rowOffer dropOffer syn) hpre 1).listening = [] := by
  have htake : (twDropInc rowOffer dropOffer syn).own.take 8 =
      ((.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr).map Ev.entry) := by
    unfold twDropInc
    dsimp only
    rw [List.map_append, List.map_cons, List.take_append_of_le_length (by simp [R1R2TimeWaitWitnesses.tsTwTr])]
    exact List.take_of_length_le (by simp [R1R2TimeWaitWitnesses.tsTwTr])
  have hent : entries ((.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr).map Ev.entry) =
      .user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr :=
    entries_map_entry _
  have hend : ended (proj R1R2TimeWaitWitnesses.tsTwTr) = false := by decide +kernel
  have htw : phase TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr) ≠ .start := by
    decide +kernel
  have hcar : (twDropInc rowOffer dropOffer syn).carried = [] := rfl
  have hag : (twDropInc rowOffer dropOffer syn).agreed = TcpAuditR3Witnesses.agreedTs := rfl
  unfold recordAt stateOf
  rw [hsub]
  simp only [current, twHostCs, htake, hcar, List.nil_append, hent, proj_setTs_cons, hag, hend,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by simp [htw])]

private theorem listener_recAt_listening (nm : Nat) (o : Bool) (o0 o2 : Option Bool)
    (rowOffer dropOffer : Bool) (syn : Rx) (hpre : List (HostEv Unit))
    (hnm : nm = 0 ∨ nm = 2)
    (hcs : twHostCs o0 o2 rowOffer dropOffer syn nm = [listenerInc 0 o])
    (hsub : subLog nm hpre =
      [ ⟨none, some (.passive ⟨some addr1, 12345, none⟩), (evOpenPassiveTag (some addr1) 0).ev⟩
      , ⟨none, none, .entry (.user 0 (.setTimestampOffer o))⟩ ]) :
    (recordAt (twHostCs o0 o2 rowOffer dropOffer syn) hpre nm).listening = [⟨some addr1, 12345, none⟩] := by
  have _ := hnm
  have haw : awaitsAt nm hpre = some ⟨some addr1, 12345, none⟩ := by
    simp [awaitsAt, hsub, evOpenPassiveTag, Ev.isOpen]
  have hlen : (subLog nm hpre).length = 2 := by rw [hsub]; rfl
  have hevs : (listenerInc 0 o).own.take 2 = listenerEvs 0 o := rfl
  have hcar : (listenerInc 0 o).carried = [] := rfl
  have hag : (listenerInc 0 o).agreed = exWireAgreed := rfl
  have hproj : proj (entries (listenerEvs 0 o)) = [] := rfl
  have hlst : listens (listenerEvs 0 o) = true := by
    simp [listens, listenerEvs, evOpenPassiveTag, entries, lastCall]
  simp [recordAt, hcs, hlen, stateOf, current, hevs, hcar, hag, hproj, ended_nil,
    show phase exWireAgreed [] = .start from rfl, hlst, haw]

private def twDropEntries (rowOffer dropOffer : Bool) (syn : Rx) : List (Entry Unit) :=
  (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr) ++
    [Entry.received (withOffer syn dropOffer) recvMore1]

private theorem entries_twDropInc_eq (rowOffer dropOffer : Bool) (syn : Rx) :
    entries (twDropInc rowOffer dropOffer syn).log = twDropEntries rowOffer dropOffer syn := by
  unfold Conn.log twDropInc twDropEntries
  dsimp only
  rw [List.nil_append, entries_map_entry]

private theorem twDropEntries_take8 (rowOffer dropOffer : Bool) (syn : Rx) :
    (twDropEntries rowOffer dropOffer syn).take 8 =
      .user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr := by
  simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr]

private theorem twDropEntries_get8 (rowOffer dropOffer : Bool) (syn : Rx) :
    (twDropEntries rowOffer dropOffer syn)[8]? =
      some (Entry.received (withOffer syn dropOffer) recvMore1) := by
  simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr]

private theorem tsTw_not_drop_lt8 (rowOffer dropOffer : Bool) (syn : Rx)
    (i : Nat) (hi : i < 8) (x : Rx) (m : RecvMore)
    (hget : (twDropEntries rowOffer dropOffer syn)[i]? = some (Entry.received x m)) :
    ¬ (timeWait TcpAuditR3Witnesses.agreedTs (proj ((twDropEntries rowOffer dropOffer syn).take i)) = true ∨
      phase TcpAuditR3Witnesses.agreedTs (proj ((twDropEntries rowOffer dropOffer syn).take i)) = .start ∧
        x.seg.isInitialSyn = true ∧ x.d.action = .replyRst) := by
  have hlen_pre : (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr).length = 8 := by
    simp [R1R2TimeWaitWitnesses.tsTwTr]
  unfold twDropEntries at hget ⊢
  rw [List.getElem?_append_left (by omega)] at hget
  rw [List.take_append_of_le_length (by omega)]
  cases i with
  | zero => simp at hget
  | succ k =>
    simp only [List.take_succ_cons, proj_setTs_cons, List.getElem?_cons_succ] at hget ⊢
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [R1R2TimeWaitWitnesses.tsTwTr, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hget
    all_goals obtain ⟨rfl, rfl⟩ := hget; intro hc; revert hc; decide +kernel

private theorem twDropEntries_no_synAck (rowOffer dropOffer : Bool) (syn : Rx)
    (j : Nat) (x : Tx) (m : SendMore)
    (hget : (twDropEntries rowOffer dropOffer syn)[j]? = some (Entry.sent x m)) :
    x.seg.isSynAck = false := by
  have hlt : j < 9 := by
    have := (List.getElem?_eq_some_iff.1 hget).1
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at this
    omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at hget
  all_goals obtain ⟨rfl, rfl⟩ := hget; decide +kernel

private def dropSideSilentRx : Rx := R1R2TimeWaitWitnesses.dropSideSyn .dropSilent
private def noRoomReplyAckRx : Rx := R1R2TimeWaitWitnesses.twSyn 4000 (some 200) .replyAck (mss := 12)
private def noRoomDropSilentRx : Rx := R1R2TimeWaitWitnesses.twSyn 4000 (some 200) .dropSilent (mss := 12)
private def cfg5961Host : LocalConfig := { R1R2TimeWaitWitnesses.cfg6191 with rfc5961Syn := true, ackThrottle := true }

private theorem tsTw_offer_true :
    timestampOfferNow TcpAuditR3Witnesses.agreedTs
      (.user 0 (.setTimestampOffer true) :: R1R2TimeWaitWitnesses.tsTwTr) = true := by
  decide +kernel

private theorem tsTw_offer_false :
    timestampOfferNow TcpAuditR3Witnesses.agreedTs
      (.user 0 (.setTimestampOffer false) :: R1R2TimeWaitWitnesses.tsTwTr) = false := by
  decide +kernel

private theorem twDrop_timestampOfferOkWith_of_host (s : Nat → List (Option Bool))
    (rowOffer dropOffer : Bool) (syn : Rx) (obs : Bool)
    (hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn dropOffer) = true)
    (hs : s 8 = [some obs]) (heq : obs = dropOffer) :
    TimestampOfferOkWith s TcpAuditR3Witnesses.agreedTs
      (twDropEntries rowOffer dropOffer syn) false := by
  refine ⟨fun j x m hj hsa => absurd hsa (by simp [twDropEntries_no_synAck rowOffer dropOffer syn j x m hj]),
    fun i x m hi htw => ?_⟩
  have hlt : i < 9 := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at this; omega
  by_cases hi8 : i < 8
  · exact absurd htw (tsTw_not_drop_lt8 rowOffer dropOffer syn i hi8 x m hi)
  · have hieq : i = 8 := by omega
    subst hieq
    have hmatch : some (Entry.received (withOffer syn dropOffer) recvMore1) = some (Entry.received x m) :=
      (twDropEntries_get8 rowOffer dropOffer syn).symm.trans hi
    have ⟨hx, _⟩ := Entry.received.inj (Option.some.inj hmatch)
    subst hx
    rw [twDropEntries_take8, proj_setTs_cons, hdrop]
    simp only [↓reduceIte, hs, withOffer]
    intro o ho; simp at ho; subst ho; exact heq.symm

private theorem twDrop_timestampOfferOkWith_of_nonDrop (s : Nat → List (Option Bool))
    (rowOffer dropOffer : Bool) (syn : Rx)
    (hndrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn dropOffer) = false)
    (hrow : dropOffer = timestampOfferNow TcpAuditR3Witnesses.agreedTs
      (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr)) :
    TimestampOfferOkWith s TcpAuditR3Witnesses.agreedTs
      (twDropEntries rowOffer dropOffer syn) false := by
  refine ⟨fun j x m hj hsa => absurd hsa (by simp [twDropEntries_no_synAck rowOffer dropOffer syn j x m hj]),
    fun i x m hi htw => ?_⟩
  have hlt : i < 9 := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at this; omega
  by_cases hi8 : i < 8
  · exact absurd htw (tsTw_not_drop_lt8 rowOffer dropOffer syn i hi8 x m hi)
  · have hieq : i = 8 := by omega
    subst hieq
    have hmatch : some (Entry.received (withOffer syn dropOffer) recvMore1) = some (Entry.received x m) :=
      (twDropEntries_get8 rowOffer dropOffer syn).symm.trans hi
    have ⟨hx, _⟩ := Entry.received.inj (Option.some.inj hmatch)
    subst hx
    rw [twDropEntries_take8, proj_setTs_cons, hndrop]
    simpa [withOffer, Bool.false_eq_true, ↓reduceIte, tsOfferSetting, timestampOfferNow] using hrow

private theorem timestampOfferOkWith_at_twSynDrop {M : Type}
    {s : Nat → List (Option Bool)} {agreed : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {i : Nat} {x : Rx} {m : RecvMore}
    (hoff : TimestampOfferOkWith s agreed tr reopened)
    (hi : tr[i]? = some (.received x m))
    (htw : timeWait agreed (proj (tr.take i)) = true)
    (hdrop : isTwSynDrop agreed (proj (tr.take i)) x = true) :
    match s i with
    | [] => x.d.timestampOffer = tsOfferSetting agreed (tr.take i) reopened
    | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting agreed (tr.take i) reopened) := by
  have h := hoff.2 i x m hi (Or.inl htw)
  rwa [hdrop, ite_eq_left rfl] at h

private theorem twDrop_timestampOfferOkWith_at8 (s : Nat → List (Option Bool))
    (rowOffer dropOffer : Bool) (syn : Rx)
    (hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn dropOffer) = true)
    (hoff : TimestampOfferOkWith s TcpAuditR3Witnesses.agreedTs
      (twDropEntries rowOffer dropOffer syn) false) :
    match s 8 with
    | [] => dropOffer = timestampOfferNow TcpAuditR3Witnesses.agreedTs
        (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr)
    | opts => ∀ o ∈ opts, dropOffer = o.getD (timestampOfferNow TcpAuditR3Witnesses.agreedTs
        (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr)) := by
  have htw8 : timeWait TcpAuditR3Witnesses.agreedTs
      (proj ((twDropEntries rowOffer dropOffer syn).take 8)) = true := by
    rw [twDropEntries_take8, proj_setTs_cons]
    exact R1R2TimeWaitWitnesses.tsTw_state.1
  have hdrop8 : isTwSynDrop TcpAuditR3Witnesses.agreedTs
      (proj ((twDropEntries rowOffer dropOffer syn).take 8)) (withOffer syn dropOffer) = true := by
    rw [twDropEntries_take8, proj_setTs_cons]
    exact hdrop
  have h8 := timestampOfferOkWith_at_twSynDrop hoff
    (twDropEntries_get8 rowOffer dropOffer syn) htw8 hdrop8
  rw [twDropEntries_take8] at h8
  simpa only [withOffer, tsOfferSetting, timestampOfferNow] using h8

/-- **Host Positive Witness.** Record `0` (lowest row index) passively listens
with Timestamps offer `false`, record `2` (higher row index) listens with offer
`true`, and TIME-WAIT record `1` has row offer `true` with Timestamps used. A
newer-TSval, lower-seq bare non-RST `<SYN>` dropped silently at `1` selects
listener `0` (`tsForNewAt = false`), so `hostStaleOffer` supplies `[some false]`:
`TimestampOfferOkWith` and `ActionOk` BOTH hold on record `1` (even though
standalone `TimestampOfferOk` rejects `false`). -/
theorem tw_stale_syn_host_pos :
    let syn := dropSideSilentRx
    let inc := twDropInc true false syn
    let log := twHostLog (some false) (some true) true false syn
    let cs := twHostCs (some false) (some true) true false syn
    let pre := log.take (log.length - 1)
    firstMatchingListener cs pre p1 = some 0 ∧
    tsForNewAt cs pre 0 = false ∧
    TimestampOfferOkWith (hostStaleOffer log cs 1 inc) TcpAuditR3Witnesses.agreedTs (entries inc.log) false ∧
    ActionOk R1R2TimeWaitWitnesses.cfg6191 TcpAuditR3Witnesses.agreedTs
      (proj R1R2TimeWaitWitnesses.tsTwOfferTr) (withOffer syn false) ∧
    ¬ TimestampOfferOk TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
  intro syn inc log cs pre
  have hpre_names : (names pre).eraseDups = [0, 2, 1] := by
    simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
    decide +kernel
  have hrec0 : (recordAt cs pre 0).listening = [⟨some addr1, 12345, none⟩] :=
    listener_recAt_listening 0 false (some false) (some true) true false syn pre (Or.inl rfl) rfl
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
  have hrec2 : (recordAt cs pre 2).listening = [⟨some addr1, 12345, none⟩] :=
    listener_recAt_listening 2 true (some false) (some true) true false syn pre (Or.inr rfl) rfl
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
  have hrec1 : (recordAt cs pre 1).listening = [] :=
    tw_recAt_1_not_listening (some false) (some true) true false syn pre
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
  have hml : firstMatchingListener cs pre p1 = some 0 := by
    unfold firstMatchingListener matchingListeners
    rw [hpre_names]
    simp [hrec0, hrec2, hrec1, awaits_listener_takes_p1, pickMin]
  have hts0 : tsForNewAt cs pre 0 = false := by
    have hsub0 : (subLog 0 pre).length = 2 := by
      simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog]
    simp [tsForNewAt, cs, twHostCs, hsub0, current, listenerInc, listenerEvs,
      evOpenPassiveTag, entries, timestampOfferNow, lastCall]
  have hoff : hostStaleOffer log cs 1 inc 8 = [some false] := by
    change (incPriorLens (cs 1) inc).map (fun prior => hostOfferAtOffset log cs 1 prior inc 8) = [some false]
    have hpr : incPriorLens (cs 1) inc = [0] := incPriorLens_singleton_self inc
    rw [hpr]
    have hlen_c : (entries inc.carried).length = 0 := rfl
    have hev8 : evIdxOfEntry inc.own 8 = some 8 := rfl
    have hh : hostIdxOfSub 1 log (0 + 8) = some pre.length := by
      simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
    have htk : log.take pre.length = pre := by simp [pre]
    have hp1 : inc.pair = p1 := rfl
    simp [hostOfferAtOffset, hlen_c, hev8, hh, htk, hp1, hml, hts0]
  have hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn false) = true := by decide +kernel
  refine ⟨hml, hts0, ?_, by decide +kernel, fun h => ?_⟩
  · rw [entries_twDropInc_eq]
    exact twDrop_timestampOfferOkWith_of_host _ true false syn false hdrop hoff rfl
  · rw [entries_twDropInc_eq] at h
    have hbad := twDrop_timestampOfferOkWith_at8 (fun _ => []) true false syn hdrop h
    dsimp only at hbad
    rw [tsTw_offer_true] at hbad
    cases hbad

/-- **Host Negative Witness.** Selected listener `0` offers Timestamps `true`,
whereas TIME-WAIT record `1` has row offer `false`. Falsely recording `b = false`
as the drop offer fails `TimestampOfferOkWith (hostStaleOffer ...)` (since
listener `0` offers `true`), and recording `b = true` fails `ActionOk` (since
RFC 6191 honors the newer-TS SYN). -/
theorem tw_stale_syn_host_neg_false_when_listener_on (b : Bool) :
    let syn := dropSideSilentRx
    let inc := twDropInc false b syn
    let log := twHostLog (some true) none false b syn
    let cs := twHostCs (some true) none false b syn
    ¬ (TimestampOfferOkWith (hostStaleOffer log cs 1 inc) TcpAuditR3Witnesses.agreedTs (entries inc.log) false ∧
      ActionOk R1R2TimeWaitWitnesses.cfg6191 TcpAuditR3Witnesses.agreedTs
        (proj (R1R2TimeWaitWitnesses.tsTwOfferTr.set 0 (.user 0 (.setTimestampOffer false))))
        (withOffer syn b)) := by
  intro syn inc log cs
  rintro ⟨hoff, hact⟩
  cases b
  · rw [entries_twDropInc_eq] at hoff
    have hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
        (withOffer syn false) = true := by decide +kernel
    have h8 := twDrop_timestampOfferOkWith_at8 (hostStaleOffer log cs 1 inc) false false syn hdrop hoff
    have hpre_names : (names (log.take 10)).eraseDups = [0, 1] := by
      simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
      decide +kernel
    have hrec0 : (recordAt cs (log.take 10) 0).listening = [⟨some addr1, 12345, none⟩] :=
      listener_recAt_listening 0 true (some true) none false false syn (log.take 10) (Or.inl rfl) rfl
        (by simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
    have hrec1 : (recordAt cs (log.take 10) 1).listening = [] :=
      tw_recAt_1_not_listening (some true) none false false syn (log.take 10)
        (by simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
    have hml : firstMatchingListener cs (log.take 10) p1 = some 0 := by
      unfold firstMatchingListener matchingListeners
      rw [hpre_names]
      simp [hrec0, hrec1, awaits_listener_takes_p1, pickMin]
    have hts0 : tsForNewAt cs (log.take 10) 0 = true := by
      have hsub0 : (subLog 0 (log.take 10)).length = 2 := by
        simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog]
      simp [tsForNewAt, cs, twHostCs, hsub0, current, listenerInc, listenerEvs,
        evOpenPassiveTag, entries, timestampOfferNow, lastCall]
    have hst : hostStaleOffer log cs 1 inc 8 = [some true] := by
      change (incPriorLens (cs 1) inc).map (fun prior => hostOfferAtOffset log cs 1 prior inc 8) = [some true]
      have hpr : incPriorLens (cs 1) inc = [0] := incPriorLens_singleton_self inc
      rw [hpr]
      have hlen_c : (entries inc.carried).length = 0 := rfl
      have hev8 : evIdxOfEntry inc.own 8 = some 8 := rfl
      have hh : hostIdxOfSub 1 log (0 + 8) = some 10 := by
        simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
      have hp1 : inc.pair = p1 := rfl
      simp [hostOfferAtOffset, hlen_c, hev8, hh, hp1, hml, hts0]
    rw [hst] at h8
    have hbad := h8 (some true) List.mem_cons_self
    cases hbad
  · revert hact; decide +kernel

/-- **No-listener fallback witness.** With no matching live listener on the
host, `firstMatchingListener` returns `none` and `hostStaleOffer` returns
`[none]`: the TIME-WAIT row's own pre-arrival setting (`true` here) is checked,
rejecting `dropOffer = false`. -/
theorem tw_stale_syn_host_no_listener_fallback :
    let syn := dropSideSilentRx
    let inc := twDropInc true false syn
    let log := twHostLog none none true false syn
    let cs := twHostCs none none true false syn
    let pre := log.take (log.length - 1)
    firstMatchingListener cs pre p1 = none ∧
    hostStaleOffer log cs 1 inc 8 = [none] ∧
    ¬ TimestampOfferOkWith (hostStaleOffer log cs 1 inc) TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
  intro syn inc log cs pre
  have hpre_names : (names pre).eraseDups = [1] := by
    simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
    decide +kernel
  have hrec1 : (recordAt cs pre 1).listening = [] :=
    tw_recAt_1_not_listening none none true false syn pre
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
  have hml : firstMatchingListener cs pre p1 = none := by
    unfold firstMatchingListener matchingListeners
    rw [hpre_names]
    simp [hrec1, pickMin]
  have hst : hostStaleOffer log cs 1 inc 8 = [none] := by
    change (incPriorLens (cs 1) inc).map (fun prior => hostOfferAtOffset log cs 1 prior inc 8) = [none]
    have hpr : incPriorLens (cs 1) inc = [0] := incPriorLens_singleton_self inc
    rw [hpr]
    have hlen_c : (entries inc.carried).length = 0 := rfl
    have hev8 : evIdxOfEntry inc.own 8 = some 8 := rfl
    have hh : hostIdxOfSub 1 log (0 + 8) = some pre.length := by
      simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
    have htk : log.take pre.length = pre := by simp [pre]
    have hp1 : inc.pair = p1 := rfl
    simp [hostOfferAtOffset, hlen_c, hev8, hh, htk, hp1, hml]
  refine ⟨hml, hst, fun hoff => ?_⟩
  rw [entries_twDropInc_eq] at hoff
  have hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn false) = true := by decide +kernel
  have h8 := twDrop_timestampOfferOkWith_at8 (hostStaleOffer log cs 1 inc) true false syn hdrop hoff
  rw [hst] at h8
  have hbad := h8 none List.mem_cons_self
  dsimp only [Option.getD] at hbad
  rw [tsTw_offer_true] at hbad
  cases hbad

/-- **No-send-room non-handoff branch.** On a bare SYN leaving zero send room
only when Timestamps are used (`mss := 12`, `noSendRoom true seg = true`), when
selected listener `0` offers `true` and the TIME-WAIT row offers `false`:
- Unthrottled RFC 5961 Challenge ACK (`.replyAck`) has `isTwSynDrop = false`, so
  `TimestampOfferOkWith` checks the TIME-WAIT row's own offer (`false`), NOT
  listener `0`'s (`true`), and `ActionOk` holds.
- Throttled Challenge ACK (`.dropSilent`) has `isTwSynDrop = true`, so
  `TimestampOfferOkWith` checks selected listener `0`'s offer (`true`) while
  `ActionOk` ALSO holds. -/
theorem tw_noSendRoom_non_handoff_branch :
    let cfg5961 := cfg5961Host
    let synAck := noRoomReplyAckRx
    let synDrop := noRoomDropSilentRx
    let incAck := twDropInc false false synAck
    let logAck := twHostLog (some true) none false false synAck
    let csAck := twHostCs (some true) none false false synAck
    let incDrop := twDropInc false true synDrop
    let logDrop := twHostLog (some true) none false true synDrop
    let csDrop := twHostCs (some true) none false true synDrop
    noSendRoom true synAck.seg = true ∧
    noSendRoom false synAck.seg = false ∧
    TimestampOfferOkWith (hostStaleOffer logAck csAck 1 incAck) TcpAuditR3Witnesses.agreedTs (entries incAck.log) false ∧
    ActionOk cfg5961 TcpAuditR3Witnesses.agreedTs
      (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer synAck false) ∧
    TimestampOfferOkWith (hostStaleOffer logDrop csDrop 1 incDrop) TcpAuditR3Witnesses.agreedTs (entries incDrop.log) false ∧
    ActionOk cfg5961 TcpAuditR3Witnesses.agreedTs
      (proj R1R2TimeWaitWitnesses.tsTwTr)
      { withOffer synDrop true with d := { (withOffer synDrop true).d with throttled := true } } := by
  intro cfg5961 synAck synDrop incAck logAck csAck incDrop logDrop csDrop
  have hns_t : noSendRoom true synAck.seg = true := by decide +kernel
  have hns_f : noSendRoom false synAck.seg = false := by decide +kernel
  have hpre_names : (names (logDrop.take 10)).eraseDups = [0, 1] := by
    simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
    decide +kernel
  have hrec0 : (recordAt csDrop (logDrop.take 10) 0).listening = [⟨some addr1, 12345, none⟩] :=
    listener_recAt_listening 0 true (some true) none false true synDrop (logDrop.take 10) (Or.inl rfl) rfl
      (by simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
  have hrec1 : (recordAt csDrop (logDrop.take 10) 1).listening = [] :=
    tw_recAt_1_not_listening (some true) none false true synDrop (logDrop.take 10)
      (by simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
  have hmlDrop : firstMatchingListener csDrop (logDrop.take 10) p1 = some 0 := by
    unfold firstMatchingListener matchingListeners
    rw [hpre_names]
    simp [hrec0, hrec1, awaits_listener_takes_p1, pickMin]
  have hts0Drop : tsForNewAt csDrop (logDrop.take 10) 0 = true := by
    have hsub0 : (subLog 0 (logDrop.take 10)).length = 2 := by
      simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog]
    simp [tsForNewAt, csDrop, twHostCs, hsub0, current, listenerInc, listenerEvs,
      evOpenPassiveTag, entries, timestampOfferNow, lastCall]
  have hstDrop : hostStaleOffer logDrop csDrop 1 incDrop 8 = [some true] := by
    change (incPriorLens (csDrop 1) incDrop).map
      (fun prior => hostOfferAtOffset logDrop csDrop 1 prior incDrop 8) = [some true]
    have hpr : incPriorLens (csDrop 1) incDrop = [0] := incPriorLens_singleton_self incDrop
    rw [hpr]
    have hlen_c : (entries incDrop.carried).length = 0 := rfl
    have hev8 : evIdxOfEntry incDrop.own 8 = some 8 := rfl
    have hh : hostIdxOfSub 1 logDrop (0 + 8) = some 10 := by
      simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
    have hp1 : incDrop.pair = p1 := rfl
    simp [hostOfferAtOffset, hlen_c, hev8, hh, hp1, hmlDrop, hts0Drop]
  have hndropAck : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer synAck false) = false := by decide +kernel
  have hdropDrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer synDrop true) = true := by decide +kernel
  refine ⟨hns_t, hns_f, ?_, Or.inr (by decide +kernel), ?_, Or.inr (by decide +kernel)⟩
  · rw [entries_twDropInc_eq]
    exact twDrop_timestampOfferOkWith_of_nonDrop _ false false synAck hndropAck tsTw_offer_false.symm
  · rw [entries_twDropInc_eq]
    exact twDrop_timestampOfferOkWith_of_host _ false true synDrop true hdropDrop hstDrop rfl

#print axioms tw_stale_syn_host_pos
#print axioms tw_stale_syn_host_neg_false_when_listener_on
#print axioms tw_stale_syn_host_no_listener_fallback
#print axioms tw_noSendRoom_non_handoff_branch

/-! ## Host-scoped TIME-WAIT hand-off ISN witnesses -/

private def wrapTwPreEntries : List (Entry Unit) :=
  let oldSyn := R1R2TimeWaitWitnesses.tsSyn
  let oldSynAck := R1R2TimeWaitWitnesses.tsSynAck
  let oldAck := R1R2TimeWaitWitnesses.tsAck
  let peerFin := R1R2TimeWaitWitnesses.tsPeerFin
  let oldFin := R1R2TimeWaitWitnesses.tsOurFin
  let peerAck := R1R2TimeWaitWitnesses.tsPeerAck
  [ .sent { oldSyn with seg.header.seq := 0xFFFFFFFE } sendMore1
  , .received { oldSynAck with arrival.segment.header.ack := 0xFFFFFFFF } recvMore1
  , .sent { oldAck with seg.header.seq := 0xFFFFFFFF } sendMore1
  , .user 15 .close
  , .received { peerFin with arrival.segment.header.ack := 0xFFFFFFFF } recvMore1
  , .sent { oldFin with seg.header.seq := 0xFFFFFFFF } sendMore1
  , .received { peerAck with arrival.segment.header.ack := 0 } recvMore1 ]

private def wrapTwInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [],
    (wrapTwPreEntries ++ [Entry.wire (.closed 60 .handOff)]).map Ev.entry⟩, p1⟩

private def hoSynAt (t : Nat) : Rx :=
  { R1R2TimeWaitWitnesses.twSyn 6000 (some 200) .process with t := t, d.timestampOffer := true }

private def hoSynAckAt (t : Nat) (iss : UInt32) : Tx :=
  let base := R1R2TimeWaitWitnesses.twSynAck true
  { base with
    t := t
    seg := { base.seg with
      header := { base.seg.header with seq := iss, ack := 6001, srcPort := 12345, dstPort := 80 } } }

private def hoListenerEvs (rx : Rx) (iss : UInt32) : List (Ev Unit) :=
  [ (evOpenPassiveTag (some addr1) 0).ev
  , .entry (.user 0 (.setTimestampOffer true))
  , .entry (.received rx recvMore1)
  , .entry (.sent (hoSynAckAt rx.t iss) sendMore1) ]

private def hoNewInc (rx : Rx) (iss : UInt32) : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [], hoListenerEvs rx iss⟩, p1⟩

private theorem hoNewInc_entries (rx : Rx) (iss : UInt32) :
    entries (hoNewInc rx iss).log =
      [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
       .received rx recvMore1, .sent (hoSynAckAt rx.t iss) sendMore1] := rfl

private def hoClampLog (rx : Rx) (iss : UInt32) : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p1, none, .entry (.received rx recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt rx.t iss) sendMore1)⟩ ]

private def hoClampCs (rx : Rx) (iss : UInt32) : Nat → List (Inc Unit)
  | 0 => [hoNewInc rx iss]
  | 1 => [wrapTwInc]
  | _ => []

private def cfgWrapClamp : LocalConfig :=
  { exWireConfig with
    isnClock := fun t => t * 250
    isnOffset := fun _ _ _ => 2 ^ 32 - 1 - 60 * 250 }

private theorem hostHandedOff_singleton_iff {M : Type} (log : List (HostEv M))
    (cs : Nat → List (Inc M)) (nm : Nat) (c : Inc M) (hcs : cs nm = [c]) :
    hostHandedOff log cs nm c = true ↔ hostHandedOffAtOffset log cs nm 0 c = true := by
  have hpr : incPriorLens (cs nm) c = [0] := by
    rw [hcs]; exact incPriorLens_singleton_self c
  unfold hostHandedOff
  rw [hpr]
  simp

private theorem hoClamp_recAt_0 (rx : Rx) (iss : UInt32) :
    (recordAt (hoClampCs rx iss) ((hoClampLog rx iss).take 9) 0).listening =
      [⟨some addr1, 12345, none⟩] := by
  have hsub : subLog 0 ((hoClampLog rx iss).take 9) =
      [ ⟨none, some (.passive ⟨some addr1, 12345, none⟩), (evOpenPassiveTag (some addr1) 0).ev⟩
      , ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] := by
    simp [hoClampLog, wrapTwInc, wrapTwPreEntries, subLog, evOpenPassiveTag]
  have haw : awaitsAt 0 ((hoClampLog rx iss).take 9) = some ⟨some addr1, 12345, none⟩ := by
    simp [awaitsAt, hsub, evOpenPassiveTag, Ev.isOpen]
  have hlen : (subLog 0 ((hoClampLog rx iss).take 9)).length = 2 := by rw [hsub]; rfl
  have hevs : (hoNewInc rx iss).own.take 2 =
      [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))] := rfl
  have hcar : (hoNewInc rx iss).carried = [] := rfl
  have hag : (hoNewInc rx iss).agreed = TcpAuditR3Witnesses.agreedTs := rfl
  have hproj : proj (entries [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))]) = [] := rfl
  have hlst : listens [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))] = true := by
    simp [listens, evOpenPassiveTag, entries, lastCall]
  simp [recordAt, hoClampCs, hlen, stateOf, current, hevs, hcar, hag, hproj, ended_nil,
    phase_nil, hlst, haw]

private theorem hoClamp_recAt_1 (rx : Rx) (iss : UInt32) :
    (recordAt (hoClampCs rx iss) ((hoClampLog rx iss).take 9) 1).listening = [] := by
  have hsub : (subLog 1 ((hoClampLog rx iss).take 9)).length = 7 := by
    simp [hoClampLog, wrapTwInc, wrapTwPreEntries, subLog]
  have htake : wrapTwInc.own.take 7 = wrapTwPreEntries.map Ev.entry := by
    unfold wrapTwInc
    rw [List.map_append, List.take_append_of_le_length (by simp [wrapTwPreEntries])]
    exact List.take_of_length_le (by simp [wrapTwPreEntries])
  have hent : entries (wrapTwPreEntries.map Ev.entry) = wrapTwPreEntries := entries_map_entry _
  have hend : ended (proj wrapTwPreEntries) = false := by decide +kernel
  have htw : phase TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) ≠ .start := by
    decide +kernel
  have hcar : wrapTwInc.carried = [] := rfl
  have hag : wrapTwInc.agreed = TcpAuditR3Witnesses.agreedTs := rfl
  unfold recordAt stateOf
  rw [hsub]
  simp only [current, hoClampCs, htake, hcar, List.nil_append, hent, hag, hend,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by simp [htw])]

private theorem wrapTw_handoff_pre_facts :
    (sndState TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries)).nxt = (0 : UInt32) ∧
    (sndState TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries)).nxt - 1 = (0xFFFFFFFF : UInt32) ∧
    ¬ ReopenIsnOk TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) (0xFFFFFFFF : UInt32) ∧
    ReopenIsnOk TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) (1 : UInt32) ∧
    timeWait TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) = true ∧
    twSynMayReopen true TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) (hoSynAt 60).seg = true := by
  unfold ReopenIsnOk
  decide +kernel

/-- **Witness 1 (Hand-off ISN clamp necessary and allowed, including wraparound).**
An active TIME-WAIT connection (`wrapTwInc`, `nxt = (0 : UInt32)`, `nxt - 1 = (0xFFFFFFFF : UInt32)`)
closes via `.handOff` at `t = 60` and passes a qualifying `<SYN>` to listener
`0`. At `t = 60`, the clock-key formula computes `(0xFFFFFFFF : UInt32)`, which fails
`ReopenIsnOk`, so the native clamp `(prev_max + 1) = (1 : UInt32)` (wrapping past `2^32`)
is both necessary for `ReopenIsnOk` and permitted by `hostHandedOff = true` and
`HandOffsOk`. -/
theorem tw_handoff_isn_clamp_necessary_and_allowed :
    let oldProto := proj (entries (wrapTwPreEntries.map Ev.entry))
    let rx := hoSynAt 60
    let log := hoClampLog rx (1 : UInt32)
    let cs := hoClampCs rx (1 : UInt32)
    let inc := hoNewInc rx (1 : UInt32)
    let formulaIss := UInt32.ofNat (cfgWrapClamp.isnClock 60 + cfgWrapClamp.isnOffset net12 12345 80)
    formulaIss = (0xFFFFFFFF : UInt32) ∧
    (sndState TcpAuditR3Witnesses.agreedTs oldProto).nxt = (0 : UInt32) ∧
    (sndState TcpAuditR3Witnesses.agreedTs oldProto).nxt - 1 = (0xFFFFFFFF : UInt32) ∧
    ¬ ReopenIsnOk TcpAuditR3Witnesses.agreedTs oldProto formulaIss ∧
    ReopenIsnOk TcpAuditR3Witnesses.agreedTs oldProto (1 : UInt32) ∧
    ¬ IsnClockDrivenOk net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries inc.log) false ∧
    HandOffsOk log cs ∧
    hostHandedOff log cs 0 inc = true ∧
    IsnClockDrivenOkWith (hostHandedOff log cs 0 inc) false net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
  intro oldProto rx log cs inc formulaIss
  have hold_eq : oldProto = proj wrapTwPreEntries := by simp [oldProto, entries_map_entry]
  obtain ⟨hnxt0, hnxt1, hnot_reopen_f, hreopen_1, htw, hmay⟩ := wrapTw_handoff_pre_facts
  have hformula : formulaIss = (0xFFFFFFFF : UInt32) := by decide +kernel
  have hnot_raw : ¬ IsnClockDrivenOk net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
    intro hraw
    have hpe := hraw rfl (entries inc.log |>.take 3, .sent (hoSynAckAt 60 1) sendMore1) (by
      change _ ∈ prefixes (entries (hoNewInc rx 1).log)
      rw [hoNewInc_entries]
      simp [prefixes, prefixesAux, rx, hoSynAt])
    dsimp only at hpe
    have hf := hpe (by decide +kernel) (by decide +kernel)
    have heq := hf.2
    revert heq
    decide +kernel
  have hnames : (names (log.take 9)).eraseDups = [0, 1] := by decide
  have hlistener : (recordAt cs (log.take 9) 0).listening = [⟨some addr1, 12345, none⟩] :=
    hoClamp_recAt_0 rx 1
  have holdRecord : (recordAt cs (log.take 9) 1).listening = [] :=
    hoClamp_recAt_1 rx 1
  have hml : firstMatchingListener cs (log.take 9) p1 = some 0 := by
    unfold firstMatchingListener matchingListeners
    rw [hnames]
    simp [hlistener, holdRecord, awaits_listener_takes_p1, pickMin]
  have hcur_tw : current (cs 1) (subLog 1 (log.take 9)).length =
      some (wrapTwInc, wrapTwPreEntries.map Ev.entry) := rfl
  have hpre0 : (hoNewInc rx (1 : UInt32)).own.take 2 =
      [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))] := rfl
  have hcur_new : current (cs 0) 2 =
      some (inc, [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))]) := by
    have hcur2 : current (cs 0) 2 = some (inc, inc.own.take 2) := by
      simp [cs, hoClampCs, current, inc, hoNewInc, hoListenerEvs]
    simpa only [inc, hpre0] using hcur2
  have hho_true : hostHandedOff log cs 0 inc = true := by
    rw [hostHandedOff_singleton_iff log cs 0 inc rfl, hostHandedOffAtOffset_receipt]
    exact ⟨{
      index := 9
      previousName := 1
      close := ⟨some p1, none, .entry (.wire (.closed 60 .handOff))⟩
      time := 60
      previous := wrapTwInc
      previousLog := wrapTwPreEntries.map Ev.entry
      recipient := ⟨some p1, none, .entry (.received rx recvMore1)⟩
      syn := rx
      more := recvMore1
      ownIndex := 2
      different := by decide
      hasRecipient := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
      atClose := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
      closes := rfl
      previousCurrent := hcur_tw
      selects := hml
      atRecipient := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
      receives := rfl
      recipientPair := rfl
      connectionPair := rfl
      sameTime := rfl
      processes := rfl
      eligible := by rw [entries_map_entry]; exact hmay
      offset := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries, subLog]
      ownBound := by decide
      ownEvent := rfl
      listenLog := [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))]
      listenerCurrent := hcur_new
      listenerLive := by decide
      listenerStart := by change phase _ [] = .start; exact phase_nil _
      listenerPassivelyOpen := by simp [listens, evOpenPassiveTag, entries, lastCall] }⟩
  have hhandoffs : HandOffsOk log cs := by
    intro j nm x t hj hev
    have hlt : j < 12 := by
      have := (List.getElem?_eq_some_iff.1 hj).1
      simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries] at this; omega
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      simp only [log, hoClampLog, wrapTwInc, wrapTwPreEntries] at hj hev
      obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (Option.some.inj hj)
      obtain rfl : (60 : Nat) = t := by cases hev; rfl
      refine ⟨wrapTwInc, wrapTwPreEntries.map Ev.entry, hcur_tw, ?_, fun _ => ?_⟩
      · refine ⟨⟨some addr1, 12345, none⟩, ?_, by simp [Awaits.takes, p1, wrapTwInc]⟩
        have allNames : names (log.take 9) = [0, 0, 1, 1, 1, 1, 1, 1, 1] := rfl
        simp [held, allNames, hlistener, holdRecord]
      · refine ⟨0, ⟨some p1, none, .entry (.received rx recvMore1)⟩, rx, recvMore1, by decide, ?_,
          rfl, rfl, rfl, by rw [entries_map_entry]; exact hmay, fun c' hc' iss hiss => ?_⟩
        · simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
        · have hsub0 : (subLog 0 (log.take 10)).length = 2 := by
            simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries, subLog]
          rw [hsub0] at hc'
          have hinc_eq : incAt (cs 0) 2 = some inc := rfl
          rw [hinc_eq] at hc'
          obtain rfl := Option.some.inj hc'
          have hiss_eq : (sndState inc.agreed inc.proto).iss = some (1 : UInt32) := by decide +kernel
          rw [hiss_eq] at hiss
          obtain rfl := Option.some.inj hiss
          rw [entries_map_entry]; exact hreopen_1
    all_goals
      simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries] at hj
      obtain ⟨_, rfl⟩ := hj
      cases hev
  have hisn_with : IsnClockDrivenOkWith (hostHandedOff log cs 0 inc) false net12 cfgWrapClamp
      TcpAuditR3Witnesses.agreedTs (entries inc.log) false :=
    fun hf => by rw [hho_true] at hf; cases hf
  refine ⟨hformula, hold_eq ▸ hnxt0, hold_eq ▸ hnxt1, hold_eq ▸ (hformula ▸ hnot_reopen_f),
    hold_eq ▸ hreopen_1, hnot_raw, hhandoffs, hho_true, hisn_with⟩

private def ordLog (rx : Rx) (iss : UInt32) : List (HostEv Unit) :=
  (hoNewInc rx iss).own.map fun e => HostEv.conn 0 ⟨some p1, none, e⟩

private def ordCs (rx : Rx) (iss : UInt32) : Nat → List (Inc Unit)
  | 0 => [hoNewInc rx iss]
  | _ => []

private theorem ord_hostHandedOff_false (rx : Rx) (iss : UInt32) :
    hostHandedOff (ordLog rx iss) (ordCs rx iss) 0 (hoNewInc rx iss) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [hostHandedOff_singleton_iff (ordLog rx iss) (ordCs rx iss) 0 (hoNewInc rx iss) rfl,
    hostHandedOffAtOffset_receipt] at h
  obtain ⟨receipt⟩ := h
  obtain ⟨entry, _, tagged⟩ := List.mem_map.mp (List.mem_of_getElem? receipt.atClose)
  exact receipt.different (HostEv.conn.inj tagged).1.symm

/-- **Witness 2 (Ordinary passive open: clock-key formula still binds).**
Without a hand-off, `hostHandedOff = false`: the clock-formula ISS (`(0xFFFFFFFF : UInt32)`
for `cfgWrapClamp` at `t = 60`) passes `IsnClockDrivenOkWith` and `IsnFormulaOk`,
whereas a non-formula value (`(1 : UInt32)`) violates both. -/
theorem ordinary_passive_open_isn_formula_binds :
    let rx := hoSynAt 60
    let incGood := hoNewInc rx (0xFFFFFFFF : UInt32)
    let incBad := hoNewInc rx (1 : UInt32)
    hostHandedOff (ordLog rx (0xFFFFFFFF : UInt32)) (ordCs rx (0xFFFFFFFF : UInt32)) 0 incGood = false ∧
    IsnClockDrivenOkWith (hostHandedOff (ordLog rx (0xFFFFFFFF : UInt32)) (ordCs rx (0xFFFFFFFF : UInt32)) 0 incGood)
      false net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries incGood.log) false ∧
    hostHandedOff (ordLog rx (1 : UInt32)) (ordCs rx (1 : UInt32)) 0 incBad = false ∧
    ¬ IsnClockDrivenOkWith (hostHandedOff (ordLog rx (1 : UInt32)) (ordCs rx (1 : UInt32)) 0 incBad)
      false net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries incBad.log) false := by
  intro rx incGood incBad
  have hfg := ord_hostHandedOff_false rx (0xFFFFFFFF : UInt32)
  have hfb := ord_hostHandedOff_false rx (1 : UInt32)
  refine ⟨hfg, fun _ => ?_, hfb, fun h => ?_⟩
  · intro _ _ pe hpe
    have hpre : entries incGood.log =
        [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
         .received rx recvMore1, .sent (hoSynAckAt 60 (0xFFFFFFFF : UInt32)) sendMore1] :=
      hoNewInc_entries rx (0xFFFFFFFF : UInt32)
    rw [hpre] at hpe
    simp [prefixes, prefixesAux] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    all_goals dsimp only
    intro _ _
    refine ⟨Nat.le_refl _, ?_⟩
    decide +kernel
  · have hb := (h hfb) rfl rfl (entries incBad.log |>.take 3, .sent (hoSynAckAt 60 (1 : UInt32)) sendMore1) (by
      have hpre : entries incBad.log =
          [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
           .received rx recvMore1, .sent (hoSynAckAt 60 (1 : UInt32)) sendMore1] :=
        hoNewInc_entries rx 1
      rw [hpre]
      simp [prefixes, prefixesAux])
    dsimp only at hb
    have hf := (hb (by decide +kernel) (by decide +kernel)).2
    revert hf
    decide +kernel

private def incompLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩)

private def incompCs : Nat → List (Inc Unit)
  | 0 => [hoNewInc (hoSynAt 60) (1 : UInt32)]
  | 1 => [wrapTwInc]
  | _ => []

private def misPairLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p2, none, .entry (.received (hoSynAt 60) recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt 60 (1 : UInt32)) sendMore1)⟩ ]

private def laterInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [], hoListenerEvs (hoSynAt 70) (1 : UInt32)⟩, p1⟩

private def scopedHandedInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [],
    hoListenerEvs (hoSynAt 60) (1 : UInt32) ++ [.entry (.wire (.closed 65 .userClose))]⟩, p1⟩

private def scopedLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p1, none, .entry (.received (hoSynAt 60) recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt 60 (1 : UInt32)) sendMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.wire (.closed 65 .userClose))⟩ ] ++
  laterInc.own.map (fun e => HostEv.conn 0 ⟨some p1, none, e⟩)

private def scopedCs : Nat → List (Inc Unit)
  | 0 => [scopedHandedInc, laterInc]
  | 1 => [wrapTwInc]
  | _ => []

private def nextRecvInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [],
    hoListenerEvs (hoSynAt 50) (0xFFFFFFFF : UInt32) ++ [.entry (.received (hoSynAt 60) recvMore1)]⟩, p1⟩

private def nextRecvLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.received (hoSynAt 50) recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt 50 (0xFFFFFFFF : UInt32)) sendMore1)⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p1, none, .entry (.received (hoSynAt 60) recvMore1)⟩ ]

private def nextRecvCs : Nat → List (Inc Unit)
  | 0 => [nextRecvInc]
  | 1 => [wrapTwInc]
  | _ => []

/-- **Witness 3 (Mismatched / incomplete hand-off and scoping grant no exemption).**
1. Incomplete hand-off (`.handOff` at log end, no following `.received`): `hostHandedOff = false`.
2. Mismatched pair (`y.pair = some p2 ≠ some p1`): `hostHandedOff = false`.
3. Mismatched time (`r.t = 61 ≠ 60`): `hostHandedOff = false`.
4. Later incarnation on the same record (`scopedCs 0 = [scopedHandedInc, laterInc]`):
   `scopedHandedInc` gets the exemption (`true`), whereas `laterInc` does NOT
   (`false`), and `IsnClockDrivenOkWith` rejects non-formula `(1 : UInt32)` on `laterInc`.
5. Mere next `.received` on an already-started incarnation (even immediately
   after a matching `.handOff` in time and 4-tuple, when `phase ≠ .start`):
   `hostHandedOff = false`. -/
theorem tw_handoff_mismatch_and_scoping_no_exemption :
    hostHandedOff incompLog incompCs 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false ∧
    hostHandedOff misPairLog (hoClampCs (hoSynAt 60) (1 : UInt32)) 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false ∧
    hostHandedOff (hoClampLog (hoSynAt 61) (1 : UInt32)) (hoClampCs (hoSynAt 61) (1 : UInt32)) 0 (hoNewInc (hoSynAt 61) (1 : UInt32)) = false ∧
    hostHandedOff scopedLog scopedCs 0 laterInc = false ∧
    ¬ IsnClockDrivenOkWith (hostHandedOff scopedLog scopedCs 0 laterInc) false net12 cfgWrapClamp
        TcpAuditR3Witnesses.agreedTs (entries laterInc.log) false ∧
    hostHandedOff nextRecvLog nextRecvCs 0 nextRecvInc = false := by
  have h1 : hostHandedOff incompLog incompCs 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hilt := receipt.hasRecipient
    generalize receipt.close = x at hi hx
    generalize receipt.index = i at hi hilt
    match i with
    | 0 | 1 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries] at hilt
    | i + 10 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries] at hi
  have h2 : hostHandedOff misPairLog (hoClampCs (hoSynAt 60) (1 : UInt32)) 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hi1 := receipt.atRecipient
    have hy_p := receipt.recipientPair
    have hc_p := receipt.connectionPair
    generalize receipt.close = x at hi hx
    generalize receipt.recipient = y at hi1 hy_p
    generalize receipt.index = i at hi hi1
    match i with
    | 0 | 1 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries] at hi1
      rcases hi1 with ⟨-, rfl⟩
      have pair := Option.some.inj hy_p
      exact p1_ne_p2 (hc_p.trans pair.symm)
    | 10 | 11 | i + 12 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  have h3 : hostHandedOff (hoClampLog (hoSynAt 61) (1 : UInt32)) (hoClampCs (hoSynAt 61) (1 : UInt32)) 0
      (hoNewInc (hoSynAt 61) (1 : UInt32)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hi1 := receipt.atRecipient
    have hy := receipt.receives
    have hrt := receipt.sameTime
    generalize receipt.close = x at hi hx
    generalize receipt.recipient = y at hi1 hy
    generalize receipt.time = t at hx hrt
    generalize receipt.syn = r at hy hrt
    generalize receipt.index = i at hi hi1
    match i with
    | 0 | 1 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries] at hi hx hi1
      rcases hi with ⟨-, rfl⟩
      obtain ⟨rfl⟩ := hx
      rcases hi1 with ⟨-, rfl⟩
      simp at hy
      obtain ⟨rfl, -⟩ := hy
      simp [hoSynAt] at hrt
    | 10 | 11 | i + 12 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  have hpr_later : incPriorLens (scopedCs 0) laterInc = [5] := by
    have hne : scopedHandedInc ≠ laterInc := by
      intro h
      have := congrArg (fun z => z.own.length) h
      simp [scopedHandedInc, laterInc, hoListenerEvs] at this
    have count : scopedHandedInc.own.length = 5 := rfl
    simp [scopedCs, incPriorLens, incPriorLens.go, Ne.symm hne, count]
  have h4 : hostHandedOff scopedLog scopedCs 0 laterInc = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    unfold hostHandedOff at h
    rw [hpr_later] at h
    simp at h
    rw [hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hlen := receipt.offset
    generalize receipt.close = x at hi hx
    generalize receipt.index = i at hi hlen
    match i with
    | 0 | 1 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      have hsub9 : (subLog 0 (scopedLog.take 10)).length = 2 := by
        simp [scopedLog, wrapTwInc, wrapTwPreEntries, subLog]
      rw [hsub9] at hlen
      omega
    | 12 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries, laterInc, hoListenerEvs, evOpenPassiveTag] at hi
      exact receipt.different hi.1
    | 10 | 11 | 13 | 14 | 15 | 16 | i + 17 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries, laterInc, hoListenerEvs, evOpenPassiveTag] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  have h5 : ¬ IsnClockDrivenOkWith (hostHandedOff scopedLog scopedCs 0 laterInc) false net12 cfgWrapClamp
      TcpAuditR3Witnesses.agreedTs (entries laterInc.log) false := by
    intro hisn
    have hb := (hisn h4) rfl rfl (entries laterInc.log |>.take 3, .sent (hoSynAckAt 70 (1 : UInt32)) sendMore1) (by
      have hpre : entries laterInc.log =
          [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
           .received (hoSynAt 70) recvMore1, .sent (hoSynAckAt 70 (1 : UInt32)) sendMore1] :=
        hoNewInc_entries (hoSynAt 70) 1
      rw [hpre]
      simp [prefixes, prefixesAux])
    dsimp only at hb
    have hf := (hb (by decide +kernel) (by decide +kernel)).2
    revert hf
    decide +kernel
  have h6 : hostHandedOff nextRecvLog nextRecvCs 0 nextRecvInc = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hlen := receipt.offset
    have hcur := receipt.listenerCurrent
    have hph := receipt.listenerStart
    generalize receipt.close = x at hi hx
    generalize receipt.ownIndex = k at hlen hcur
    generalize receipt.listenLog = preEvs at hcur hph
    generalize receipt.index = i at hi hlen
    match i with
    | 0 | 1 | 2 | 3 =>
      simp [nextRecvLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp [nextRecvLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 11 =>
      have hsub11 : (subLog 0 (nextRecvLog.take 12)).length = 4 := by
        simp [nextRecvLog, wrapTwInc, wrapTwPreEntries, subLog]
      rw [hsub11, Nat.zero_add] at hlen
      subst hlen
      have hcur4 : current (nextRecvCs 0) 4 = some (nextRecvInc, hoListenerEvs (hoSynAt 50) (0xFFFFFFFF : UInt32)) := by
        simp [nextRecvCs, nextRecvInc, current, hoListenerEvs]
      rw [hcur4] at hcur
      have hpre_eq := (Prod.mk.inj (Option.some.inj hcur)).2
      subst hpre_eq
      have hph_synRecv : phase nextRecvInc.agreed (proj (entries (hoListenerEvs (hoSynAt 50) (0xFFFFFFFF : UInt32)))) ≠ .start := by
        decide +kernel
      exact hph_synRecv hph
    | 12 | i + 13 =>
      simp [nextRecvLog, wrapTwInc, wrapTwPreEntries] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

#print axioms tw_handoff_isn_clamp_necessary_and_allowed
#print axioms ordinary_passive_open_isn_formula_binds
#print axioms tw_handoff_mismatch_and_scoping_no_exemption

end R3Witnesses
end TcpProtoSpec
