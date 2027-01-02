import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import RfcFormTcpR3Fixtures

/-! # Reusable `ValidTrace` and `EndpointTrace` proofs for the witnesses -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## Reusable `ValidTrace` and `EndpointTrace` proofs -/

private def res {ε α : Type} : Except ε α → Sum ε α
  | .error e => .inl e
  | .ok a => .inr a

theorem ended_nil : ended ([] : List Event) = false := rfl
theorem phase_nil (a : Agreed) : phase a [] = .start := rfl
private theorem sndState_nil (a : Agreed) : sndState a [] = SndState.init := rfl

theorem syn2_validTrace :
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
theorem endpointTrace_openActive_syn (tOpen : Nat) (tx : Tx)
    (hle : tOpen ≤ tx.t)
    (hvt : ValidTrace exWireCfgOf 0 net12 0 exWireAgreed [.sent tx])
    (hsyn : tx.seg.header.flags.syn = true)
    (hack : tx.seg.header.flags.ack = false)
    (hfin : tx.seg.header.flags.fin = false)
    (hdata : tx.seg.data = [])
    (hisn : IsnShown (Message := Unit) net12 exWireConfig exWireAgreed [.user tOpen (.openActive (some addr1) false none)] tx) :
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
  · -- RetransmitTimingOk and TimerExpiryOk
    refine ⟨fun pe hp => ?_, fun pe hp => by
      rw [hpref] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> trivial⟩
    rw [hpref] at hp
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
    refine ⟨?_, ?_⟩
    · intro i j _ _ _ _ _ hij hi hj
      match i, j with
      | 0, _ | _, 0 | i + 2, _ | _, j + 2 => simp [tr] at hi hj
      | 1, 1 => omega
    · intro i j _ _ _ _ hij hi hj
      match i, j with
      | 0, _ | _, 0 | i + 2, _ | _, j + 2 => simp [tr] at hi hj
      | 1, 1 => omega
  · -- R2Ok
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
    · -- Our <SYN> is not acknowledged, so no window waits and no send is a window probe.
      intro j _ _ hj probe
      match j with
      | 0 | j + 2 => simp [tr] at hj
      | 1 =>
        have hp0 : proj (tr.take 1) = [] := rfl
        simp [isWindowProbe, windowWaits, zeroWindowRegime, hp0, sndState_nil, SndState.init] at probe
    · intro i _ hi
      match i with
      | 0 | 1 | i + 2 => simp [probeTimedOut, tr] at hi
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
            fun i _ _ hi => by match i with | 0 | 1 | i + 2 => simp [tr] at hi,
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
theorem endpointTrace_passive_closed (t : Nat) :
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
  · constructor <;> intro pe hp <;> rw [hpref] at hp <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl <;> trivial
  · intro i _ _ _ hi; match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi
  · intro k _ _ hk; match k with | 0 | 1 | 2 | k + 3 => simp [tr] at hk
  · intro _ j _ _ _ _ _ _ _ hj; match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj
  · refine ⟨fun i _ _ _ _ _ _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun i _ _ _ _ _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi⟩
  · refine ⟨fun j _ _ hj => by match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj,
            fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
            fun pe hp => by
              rw [hpref] at hp
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> trivial,
            fun j _ _ hj => by match j with | 0 | 1 | 2 | j + 3 => simp [tr] at hj,
            fun i _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [probeTimedOut, tr] at hi⟩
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
            fun i _ _ hi => by match i with | 0 | 1 | 2 | i + 3 => simp [tr] at hi,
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
theorem endpointTrace_passive_only (t : Nat) :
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
  · constructor <;> intro pe hp <;> rw [hpref] at hp <;> simp only [List.mem_singleton] at hp <;> subst hp <;> trivial
  · intro i _ _ _ hi; match i with | 0 | i + 1 => simp [tr] at hi
  · intro k _ _ hk; match k with | 0 | k + 1 => simp [tr] at hk
  · intro _ j _ _ _ _ _ _ _ hj; match j with | 0 | j + 1 => simp [tr] at hj
  · refine ⟨fun i _ _ _ _ _ _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun i _ _ _ _ _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi⟩
  · refine ⟨fun j _ _ hj => by match j with | 0 | j + 1 => simp [tr] at hj,
            fun i _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
            fun pe hp => by rw [hpref] at hp; simp only [List.mem_singleton] at hp; subst hp; trivial,
            fun j _ _ hj => by match j with | 0 | j + 1 => simp [tr] at hj,
            fun i _ hi => by match i with | 0 | i + 1 => simp [probeTimedOut, tr] at hi⟩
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
            fun i _ _ hi => by match i with | 0 | i + 1 => simp [tr] at hi,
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

end R3Witnesses
end TcpProtoSpec
