import TcpLayer.Lemmas.Handshake.Arrive.Base
import TcpLayer.Lemmas.User
import CodecMeaning

/-! # Phase 1 endpoint-trace & ring-buffer lemmas

Pure `TcpProtoSpec` endpoint-trace lemmas and `ring.Ring.copy_into_free`
well-formedness preservation used by Phase 1 (`OpenPassive`, `OpenActive`,
fast-path bad-checksum `Dropped`):

* `tcpEndpointConfig_valid` and `tcpLocalConfigOf_timestamps`
* `unspecified_remote_eq` and `open_active_refusal_none_facts`
* `validTrace_nil`, `validFinishedTrace_nil`, `validTrace_closed_abort`,
  `validFinishedTrace_closed_abort`
* `endpointTraceUntimed_openPassive_singleton` and
  `endpointFinished_openPassive_singleton`
* `endpointTraceUntimed_openActive_singleton` and
  `endpointFinished_openActive_reclaimed` (finishing a fresh active OPEN via
  pure `Own` events `[.reclaimed t', .wire (.closed t' .abort)]`)
* `copy_into_free_preserves_ring` (`RingWf` + capacity preservation on
  speculative fast-path RX copy followed by bad checksum)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeArriveBase

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTrace

/-! ## `tcpEndpointConfig.Valid` and `open_active_refusal` facts -/

theorem tcpEndpointConfig_valid : tcpEndpointConfig.Valid := by
  unfold EndpointConfig.Valid tcpEndpointConfig
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    (fun cap h => by cases h; exact ⟨by norm_num, by norm_num, by norm_num⟩),
    (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun r2 h => by cases h; simp [Threshold.lt]),
    (fun r2 h => by cases h; simp [Threshold.lt]),
    (fun ms h => by cases h; omega),
    (fun _ h => nomatch h),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem tcpLocalConfigOf_timestamps (receiveBytes : Usize) (key : Std.Array U8 32#usize) :
    (tcpLocalConfigOf receiveBytes key).timestampsForNew = tcpEndpointConfig.timestampsForNew :=
  rfl

theorem unspecified_remote_eq (n : fictionet_proto_tcp.segment.Network) :
    user.unspecified_remote n = ok (netOf n).remoteUnspecified := by
  cases n with
  | V4 s d =>
    unfold user.unspecified_remote netOf Network.remoteUnspecified
    simp only [ok.injEq]
    have hd : d.bv.toNat = d.val := rfl
    rw [hd, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  | V6 s d =>
    unfold user.unspecified_remote netOf Network.remoteUnspecified
    simp only [ok.injEq]
    have hd : d.bv.toNat = d.val := rfl
    rw [hd, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h

theorem open_active_refusal_none_facts {B E : Type} (c : conn.Conn B E) (ends : conn.Ends)
    (href : user.Conn.open_active_refusal c ends = ok none) :
    (c.state = .Closed ∨ c.state = .Listen) ∧
    ends.remote_port ≠ 0#u16 ∧
    (netOf ends.network).remoteInvalid = false := by
  have hunsp := unspecified_remote_eq ends.network
  have hinv := TcpLayerUser.invalid_remote_eq ends.network
  have hinv' : user.invalid_remote ends.network = ok (netOf ends.network).remoteGroup := by
    rw [hinv]; cases ends.network <;> rfl
  unfold user.Conn.open_active_refusal at href
  rw [hunsp, hinv'] at href
  cases hst : c.state with
  | Closed | Listen =>
    simp only [hst, bind_ok] at href
    cases hru : (netOf ends.network).remoteUnspecified with
    | true => simp [hru] at href
    | false =>
      simp only [hru, Bool.false_or] at href
      by_cases hp : ends.remote_port = 0#u16
      · simp [hp] at href
      · simp only [hp, ↓reduceIte] at href
        cases hrg : (netOf ends.network).remoteGroup with
        | true => simp [hrg] at href
        | false =>
          refine ⟨by simp, hp, ?_⟩
          simp [Network.remoteInvalid, hrg, hru]
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    simp [hst] at href

/-! ## `ValidTrace` / `ValidFinishedTrace` on `[]` and `[.closed t .abort]` -/

theorem validTrace_nil (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) :
    ValidTrace (tcpLocalConfigOf receiveBytes) key net 0 a [] := by
  unfold ValidTrace
  have hmax : (tcpLocalConfigOf receiveBytes key).mmsR ≤ maxSegmentLen net := by
    cases net <;> simp [tcpLocalConfigOf, maxSegmentLen]
  have hip : fixedHeaderLen ≤ ((tcpLocalConfigOf receiveBytes key).pathVersion net.version).initialPathLimit ∧
      ((tcpLocalConfigOf receiveBytes key).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net := by
    cases net <;> simp [tcpLocalConfigOf, LocalConfig.pathVersion, Network.version,
      LocalConfig.initialPathLimit, fixedHeaderLen, maxSegmentLen]
  refine ⟨?_, ?_, hmax, ?_, hip.1, hip.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp at hx
  · simp [tcpLocalConfigOf, fixedHeaderLen]
  · intro cap h; simp [tcpLocalConfigOf] at h
  · simp [TimesOk]
  · intro _ h; simp [txs] at h
  · intro h; simp [ourSyns, txs] at h
  · simp [AckDeadlinesOk]
  · refine ⟨fun n => by simp [acksSpent, rxs, withPrefix, withPrefixAux],
      fun pe hpe => by simp [withPrefix, withPrefixAux] at hpe⟩
  · intro pe hpe; simp [withPrefix, withPrefixAux] at hpe

theorem validFinishedTrace_nil (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) :
    ValidFinishedTrace (tcpLocalConfigOf receiveBytes) key net 0 a [] := by
  refine ⟨validTrace_nil receiveBytes key net a, rfl, rfl, ?_, ?_⟩
  · intro i r hi; simp at hi
  · intro h; simp [lastAck, timeWait, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs] at h

theorem validTrace_closed_abort (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t : Nat) :
    ValidTrace (tcpLocalConfigOf receiveBytes) key net 0 a [.closed t .abort] := by
  unfold ValidTrace
  have hmax : (tcpLocalConfigOf receiveBytes key).mmsR ≤ maxSegmentLen net := by
    cases net <;> simp [tcpLocalConfigOf, maxSegmentLen]
  have hip : fixedHeaderLen ≤ ((tcpLocalConfigOf receiveBytes key).pathVersion net.version).initialPathLimit ∧
      ((tcpLocalConfigOf receiveBytes key).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net := by
    cases net <;> simp [tcpLocalConfigOf, LocalConfig.pathVersion, Network.version,
      LocalConfig.initialPathLimit, fixedHeaderLen, maxSegmentLen]
  refine ⟨?_, ?_, hmax, ?_, hip.1, hip.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp at hx
  · simp [tcpLocalConfigOf, fixedHeaderLen]
  · intro cap h; simp [tcpLocalConfigOf] at h
  · simp [TimesOk]
  · intro _ h; simp [txs, Event.tx?] at h
  · intro h; simp [ourSyns, txs, Event.tx?] at h
  · intro i j r _ hi; cases i <;> simp at hi
  · refine ⟨fun n => ?_, fun pe hpe => ?_⟩
    · cases n <;> simp [acksSpent, withPrefix, withPrefixAux, rxs, Event.rx?]
    · rcases pe with ⟨p, e⟩
      simp only [withPrefix, withPrefixAux, List.mem_singleton, Prod.mk.injEq] at hpe
      rcases hpe with ⟨rfl, rfl⟩
      trivial
  · intro pe hpe
    rcases pe with ⟨p, e⟩
    simp only [withPrefix, withPrefixAux, List.mem_singleton, Prod.mk.injEq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    refine ⟨⟨fun ps hps => by simp [peerSyn, rxs, Event.rx?] at hps,
        fun hhs => by simp [handshakeSeen, peerSyns, ourSyns, rxs, txs, Event.rx?, Event.tx?] at hhs⟩,
      rfl, fun h => by simp [awaitingRstClose, lastRxTx] at h,
      fun h => by simp [pendingAbort, withPrefix, withPrefixAux] at h,
      fun h => by simp [lastAck, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs, Event.rx?, Event.tx?] at h,
      fun h => by simp [timeWait, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs, Event.rx?, Event.tx?] at h,
      fun h => by simp [abortMayRst, synced, phase, established, handshakeSeen, peerSyn, peerSyns, ourSyns, rxs, txs, Event.rx?, Event.tx?] at h⟩

theorem validFinishedTrace_closed_abort (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t : Nat) :
    ValidFinishedTrace (tcpLocalConfigOf receiveBytes) key net 0 a [.closed t .abort] := by
  refine ⟨validTrace_closed_abort receiveBytes key net a t, rfl, rfl, ?_, ?_⟩
  · intro i r hi; cases i <;> simp at hi
  · intro _; simp [ended, withPrefix, withPrefixAux]

/-! ## `EndpointTraceUntimed` and `EndpointFinished` for fresh OPEN logs -/

/-- Fresh passive OPEN `[.user t (.openPassive la)]` is immediately
`EndpointFinished` (and hence `EndpointTraceUntimed` and `AckDeadlinesOk`). -/
theorem endpointFinished_openPassive_singleton {M : Type}
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t : Nat) (la : Option AddressesRoutes.Address)
    (hla : ∀ l, la = some l → net.localAddress = l) :
    EndpointFinished (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openPassive la)] : List (Entry M)) false := by
  have hproj : proj ([Entry.user t (.openPassive la)] : List (Entry M)) = [] := rfl
  have hvt := validTrace_nil receiveBytes key net a
  have hvft := validFinishedTrace_nil receiveBytes key net a
  have htr : EndpointTrace (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openPassive la)] : List (Entry M)) false := by
    refine ⟨?_, ?_, tcpEndpointConfig_valid, rfl, by rw [hproj]; exact hvt,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [List.mem_singleton] at he; subst he; trivial
    · intro i j hij x y hx hy
      have hi : i < 1 := (List.getElem?_eq_some_iff.mp hx).1
      have hj : j < 1 := (List.getElem?_eq_some_iff.mp hy).1
      omega
    -- RttClearOk .. CwndReducedOk (15 conjuncts)
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro i j t' _ hi; cases i <;> simp at hi
    · intro k t' r hk; cases k <;> simp at hk
    · intro i j s n x m _ _ hi; cases i <;> simp at hi
    · intro i j x m z n y _ hi; cases i <;> simp at hi
    · refine ⟨fun j z n hj => by cases j <;> simp at hj, fun i t' hi => by cases i <;> simp at hi⟩
    · intro i t' c _ hi; cases i <;> simp at hi
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · refine ⟨fun pe hpe => by simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial,
        fun i t' hi => by cases i <;> simp at hi, fun i x m hi => by cases i <;> simp at hi,
        fun i t' n hi => by cases i <;> simp at hi⟩
    · intro i j s n x m _ hi; cases i <;> simp at hi
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · refine ⟨fun i x m hi => by cases i <;> simp at hi, fun i x m hi => by cases i <;> simp at hi⟩
    · intro i x m pc hi; cases i <;> simp at hi
    · refine ⟨fun i t' c pc hi => by cases i <;> simp at hi,
        fun i t' hi => by cases i <;> simp at hi,
        fun i x m pc hi => by cases i <;> simp at hi,
        fun i t' hi => by cases i <;> simp at hi⟩
    -- CloseReportOk .. ReportSoundOk (24 conjuncts)
    · intro i hi; simp at hi
    · intro i x m hi; cases i <;> simp at hi
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro i x m hi; cases i <;> simp at hi
    -- UserCallsStateOk
    · intro pe hpe
      simp only [prefixes, prefixesAux, List.mem_singleton] at hpe
      subst hpe
      simp [connectionLive]
    -- OpenOk
    · refine ⟨fun i t' c hi => ?_, fun i t' c e hi => by cases i <;> simp at hi⟩
      cases i with
      | succ k => simp at hi
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.user.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        refine ⟨(fun l hl => ?_), (fun _ _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        rcases hl with ⟨_, _, h⟩ | h
        · exact nomatch h
        · cases h
          exact ⟨hla l rfl, fun _ _ hm => by simp at hm, fun _ _ hm => by simp at hm⟩
    -- PushOk
    · intro _ pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    -- IcmpOk
    · exact ⟨⟨fun i t' c hi => by cases i <;> simp at hi, fun i t' e hi => by cases i <;> simp at hi⟩,
        fun i t' e hi => by cases i <;> simp at hi⟩
    -- IpFieldsOk
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    -- LossRecoveryOk
    · refine ⟨fun i t' y hi => by cases i <;> simp at hi,
        by rfl,
        fun i x m hi => by cases i <;> simp at hi,
        fun i x m hi => by cases i <;> simp at hi,
        fun i j s n x m hi => by cases i <;> simp at hi,
        fun i t' y hi => by cases i <;> simp at hi,
        fun i s n e r hi => by cases i <;> simp at hi⟩
    -- LocalAddressOk
    · intro i j x m _ hj; cases j <;> simp at hj
    -- ReturnRouteFromOptionOk
    · intro x m hm; simp at hm
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro pe hpe _; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    -- AbortCloseOk, RefusedOk, CloseCallOk, LossDetectedOk, SynRequiresOpenOk, UserTimeoutOk, ReportSoundOk
    · intro i t' hi; cases i <;> simp at hi
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · refine ⟨fun i t' hi => by cases i <;> simp at hi, fun i t' hi => by cases i <;> simp at hi⟩
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
    · refine ⟨fun i t' hi => by cases i <;> simp at hi, fun i t' hi => by cases i <;> simp at hi⟩
    · exact ⟨fun i t' r hi => by cases i <;> simp at hi,
        ⟨fun i x m hi => by cases i <;> simp at hi, fun i x m hi => by cases i <;> simp at hi⟩,
        fun i x m hi => by cases i <;> simp at hi,
        fun _ pe hpe => by simp [prefixes, prefixesAux] at hpe; subst pe; trivial⟩
  refine ⟨htr, by rw [hproj]; exact hvft, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i x m hi => by cases i <;> simp at hi,
      fun i t' c hi => by cases i <;> simp at hi,
      fun i x m hi => by cases i <;> simp at hi,
      fun i t' e hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi,
      fun i t' y hi => by cases i <;> simp at hi,
      fun i x m hi => by cases i <;> simp at hi,
      fun i t' y hi => by cases i <;> simp at hi,
      fun i j s n x m _ hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi⟩
  · intro h; simp [Entry.closeCall] at h
  · intro h; simp [Entry.abortCall] at h
  · intro i t' y hi; cases i <;> simp at hi
  · intro i t' l r hi; cases i <;> simp at hi

theorem endpointTraceUntimed_openPassive_singleton {M : Type}
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t : Nat) (la : Option AddressesRoutes.Address)
    (hla : ∀ l, la = some l → net.localAddress = l) :
    EndpointTraceUntimed (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openPassive la)] : List (Entry M)) false :=
  ((endpointTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _ _ _).mp
    (endpointFinished_openPassive_singleton receiveBytes key net a t la hla).1).1

/-- Fresh active OPEN `[.user t (.openActive (some la) false none)]` satisfies
`EndpointTraceUntimed` whenever `net.localAddress = la` and
`net.remoteInvalid = false`. -/
theorem endpointTraceUntimed_openActive_singleton {M : Type}
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t : Nat) (la : AddressesRoutes.Address)
    (hla : net.localAddress = la) (hvalid : net.remoteInvalid = false) :
    EndpointTraceUntimed (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openActive (some la) false none)] : List (Entry M)) false := by
  have hproj : proj ([Entry.user t (.openActive (some la) false none)] : List (Entry M)) = [] := rfl
  have hvt := ((validTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _).mp
    (validTrace_nil receiveBytes key net a)).1
  refine ⟨?_, ?_, tcpEndpointConfig_valid, rfl, by rw [hproj]; exact hvt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp only [List.mem_singleton] at he; subst he; trivial
  · intro i j hij x y hx hy
    have hi : i < 1 := (List.getElem?_eq_some_iff.mp hx).1
    have hj : j < 1 := (List.getElem?_eq_some_iff.mp hy).1
    omega
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro i j t' _ hi; cases i <;> simp at hi
  · intro k t' r hk; cases k <;> simp at hk
  · intro i j s n x m _ _ hi; cases i <;> simp at hi
  · intro i j x m z n y _ hi; cases i <;> simp at hi
  · refine ⟨fun j z n hj => by cases j <;> simp at hj, fun i t' hi => by cases i <;> simp at hi⟩
  · intro i t' c _ hi; cases i <;> simp at hi
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · refine ⟨fun pe hpe => by simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial,
      fun i t' hi => by cases i <;> simp at hi, fun i x m hi => by cases i <;> simp at hi,
      fun i t' n hi => by cases i <;> simp at hi⟩
  · intro i j s n x m _ hi; cases i <;> simp at hi
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · refine ⟨fun i x m hi => by cases i <;> simp at hi, fun i x m hi => by cases i <;> simp at hi⟩
  · intro i x m pc hi; cases i <;> simp at hi
  · refine ⟨fun i t' c pc hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi,
      fun i x m pc hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi⟩
  · intro i hi; simp at hi
  · intro i x m hi; cases i <;> simp at hi
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro i x m hi; cases i <;> simp at hi
  -- UserCallsStateOk
  · intro pe hpe
    simp only [prefixes, prefixesAux, List.mem_singleton] at hpe
    subst hpe
    left; simp [connectionLive]
  -- OpenOk
  · refine ⟨fun i t' c hi => ?_, fun i t' c e hi => by cases i <;> simp at hi⟩
    cases i with
    | succ k => simp at hi
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.user.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      refine ⟨(fun l hl => ?_), (fun _ _ h => nomatch h), (fun l b r h => ?_)⟩
      · rcases hl with ⟨_, _, h⟩ | h
        · cases h
          exact ⟨hla, fun _ _ hm => by simp at hm, fun _ _ hm => by simp at hm⟩
        · exact nomatch h
      · cases h; exact ⟨rfl, hvalid⟩
  · intro _ pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · exact ⟨⟨fun i t' c hi => by cases i <;> simp at hi, fun i t' e hi => by cases i <;> simp at hi⟩,
      fun i t' e hi => by cases i <;> simp at hi⟩
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · refine ⟨fun i t' y hi => by cases i <;> simp at hi,
      by rfl,
      fun i x m hi => by cases i <;> simp at hi,
      fun i x m hi => by cases i <;> simp at hi,
      fun i j s n x m hi => by cases i <;> simp at hi,
      fun i t' y hi => by cases i <;> simp at hi,
      fun i s n e r hi => by cases i <;> simp at hi⟩
  · intro i j x m _ hj; cases j <;> simp at hj
  · intro x m hm; simp at hm
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro pe hpe _; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro i t' hi; cases i <;> simp at hi
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · refine ⟨fun i t' hi => by cases i <;> simp at hi, fun i t' hi => by cases i <;> simp at hi⟩
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · refine ⟨fun i t' hi => by cases i <;> simp at hi, fun i t' hi => by cases i <;> simp at hi⟩
  · exact ⟨fun i t' r hi => by cases i <;> simp at hi,
      ⟨fun i x m hi => by cases i <;> simp at hi, fun i x m hi => by cases i <;> simp at hi⟩,
      fun i x m hi => by cases i <;> simp at hi,
      fun _ pe hpe => by simp [prefixes, prefixesAux] at hpe; subst pe; trivial⟩

/-- A fresh active OPEN can be finished cleanly via pure `Own` events
`[.reclaimed t', .wire (.closed t' .abort)]` at any `t' ≥ t`, discharging
`ActiveOpenSentOk` and `Recoverable` without synthesizing a wire `<SYN>`. -/
theorem endpointFinished_openActive_reclaimed {M : Type}
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t t' : Nat) (la : AddressesRoutes.Address)
    (hle : t ≤ t') (hla : net.localAddress = la) (hvalid : net.remoteInvalid = false) :
    EndpointFinished (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openActive (some la) false none),
        Entry.reclaimed t', Entry.wire (.closed t' .abort)] : List (Entry M)) false := by
  let tr : List (Entry M) :=
    [.user t (.openActive (some la) false none), .reclaimed t', .wire (.closed t' .abort)]
  have hproj : proj tr = [.closed t' .abort] := rfl
  have hvt := validTrace_closed_abort receiveBytes key net a t'
  have hvft := validFinishedTrace_closed_abort receiveBytes key net a t'
  have hend : ended (proj tr) = true := by rw [hproj]; simp [ended, withPrefix, withPrefixAux]
  have htr : EndpointTrace (tcpLocalConfigOf receiveBytes) key net 0 tcpEndpointConfig a tr false := by
    refine ⟨?_, ?_, tcpEndpointConfig_valid, rfl, by rw [hproj]; exact hvt,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [tr, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h | h <;> (rw [h]; trivial)
    · intro i j hij x y hx hy
      match i, j with
      | 0, 1 => simp [tr] at hx hy; subst hx hy; exact hle
      | 0, 2 => simp [tr] at hx hy; subst hx hy; exact hle
      | 1, 2 => simp [tr] at hx hy; subst hx hy; exact le_rfl
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => omega
      | _, _ + 3 => simp [tr] at hy
      | _ + 3, _ => simp [tr] at hx
    -- RttClearOk .. CwndReducedOk (15 conjuncts)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro i j t0 _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro k t0 r hk; match k with | 0 | 1 | 2 | _ + 3 => simp [tr] at hk
    · intro i j s n x m _ _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro i j x m z n y _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · refine ⟨fun j z n hj => by match j with | 0 | 1 | 2 | _ + 3 => simp [tr] at hj,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i t0 c hc hi; match i with | 0 | 1 | 2 | _ + 3 => rcases hc with rfl | rfl <;> simp [tr] at hi
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun pe hpe => by
          simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
          rcases hpe with h | h | h <;> (rw [h]; trivial),
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 n hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i j s n x m _ hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i x m pc hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · refine ⟨fun i t0 c pc hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m pc hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    -- CloseReportOk
    · intro i hi
      refine ⟨fun x m hx => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hx,
        fun t0 c hc hfin => ?_⟩
      match i with
      | 0 | 1 | _ + 3 => simp [tr] at hc
      | 2 =>
        simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.wire.injEq, Event.closed.injEq] at hc
        rcases hfin with rfl | rfl <;> exact absurd hc.2 (by decide)
    -- UrgentReportOk, SendUrgentOk, WindowUpdateBackedOk
    · intro i x m hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro i x m hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
    -- UserCallsStateOk
    · intro pe hpe
      simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h
      · rw [h]; left; simp [connectionLive]
      · rw [h]; trivial
      · rw [h]; trivial
    -- OpenOk
    · refine ⟨fun i t0 c hi => ?_, fun i t0 c e hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
      match i with
      | 1 | 2 | _ + 3 => simp [tr] at hi
      | 0 =>
        simp only [tr, List.getElem?_cons_zero, Option.some.injEq, Entry.user.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        refine ⟨(fun l hl => ?_), (fun _ _ h => nomatch h), (fun l b r h => ?_)⟩
        · rcases hl with ⟨_, _, h⟩ | h
          · cases h
            exact ⟨hla, fun _ _ hm => by simp [tr] at hm, fun _ _ hm => by simp [tr] at hm⟩
          · exact nomatch h
        · cases h; exact ⟨rfl, hvalid⟩
    -- PushOk, IcmpOk, IpFieldsOk, LossRecoveryOk, LocalAddressOk, ReturnRouteFromOptionOk
    · intro _ pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨⟨fun i t0 c hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
          fun i t0 e hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩,
        fun i t0 e hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        by rfl,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i j s n x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i s n e r hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro i j x m _ hj; match j with | 0 | 1 | 2 | _ + 3 => simp [tr] at hj
    · intro x m hm; simp [tr] at hm
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe _
      simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; try trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    -- AbortCloseOk
    · intro i t0 hi
      match i with
      | 0 | 1 | _ + 3 => simp [tr] at hi
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, by omega, t', rfl⟩))))
    -- RefusedOk, CloseCallOk, LossDetectedOk, SynRequiresOpenOk, UserTimeoutOk, ReportSoundOk
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · intro pe hpe; simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
    · refine ⟨fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    · refine ⟨fun i t0 r hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        ⟨fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
          fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩,
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi, ?_⟩
      intro _ pe hpe
      simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
      rcases hpe with h | h | h <;> (rw [h]; trivial)
  refine ⟨htr, by rw [hproj]; exact hvft, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 c hi hfin => ?_,
      fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 e hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 y hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i j s n x m _ hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
      fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi⟩
    match i with
    | 0 | 1 | _ + 3 => simp [tr] at hi
    | 2 =>
      simp only [tr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Entry.wire.injEq, Event.closed.injEq] at hi
      rcases hfin with rfl | rfl <;> exact absurd hi.2 (by decide)
  · intro h; simp [tr, Entry.closeCall] at h
  · intro _; exact hend
  · intro i t0 y hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
  · intro _ _ _ _ _ _ _; exact Or.inr hend

/-! ## `ring.Ring.copy_into_free` preserves `RingWf` and buffer length -/

/-- `ring.Ring.copy_into_free` preserves `start`, `len`, and the lawful view
length `(lw.view r.storage).length`, hence preserves `RingWf` even when a
fast-path speculative copy is followed by a bad TCP checksum. -/
theorem copy_into_free_preserves_ring {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM)
    (r r' : ring.Ring B) (sum sum' : fictionet_codec.checksum.Internet) (data : Slice U8)
    (h : ring.Ring.copy_into_free bR bM r sum data = ok (r', sum')) :
    (lw.view r'.storage).length = (lw.view r.storage).length ∧
    r'.start = r.start ∧ r'.len = r.len := by
  unfold ring.Ring.copy_into_free at h
  rw [lw.as_ref, bind_ok] at h
  by_cases hzero : ((Slice.len (lw.view r.storage) = 0#usize) || (Slice.len data = 0#usize)) = true
  · simp only [hzero, ↓reduceIte] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
    exact ⟨rfl, rfl, rfl⟩
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨at', _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨_, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨first, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨s1, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨⟨s2, back0⟩, hmut0, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨back0', hmut0', hview0⟩ := lw.as_mut r.storage
    rw [hmut0'] at hmut0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hmut0)
    obtain ⟨i2, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨⟨s3, back1⟩, hs3, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hback1_len : ∀ x : Slice U8,
        (back1 x).length = (lw.view r.storage).length := by
      intro x
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hs3
      split at hs3
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hs3)
        simp [Slice.setSlice!, Slice.length]
      · simp at hs3
    obtain ⟨⟨_, sum1, s4⟩, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have ht_view : lw.view (back0' (back1 s4)) = back1 s4 :=
      hview0 (back1 s4) (hback1_len s4)
    have ht_len : (lw.view (back0' (back1 s4))).length = (lw.view r.storage).length := by
      rw [ht_view]; exact hback1_len s4
    split at h
    · obtain ⟨s5, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain ⟨⟨s7, back2⟩, hmut2, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain ⟨back2', hmut2', hview2⟩ := lw.as_mut (back0' (back1 s4))
      rw [hmut2'] at hmut2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hmut2)
      obtain ⟨i3, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain ⟨⟨s8, back3⟩, hs8, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      have hback3_len : ∀ x : Slice U8,
          (back3 x).length = (lw.view (back0' (back1 s4))).length := by
        intro x
        simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hs8
        split at hs8
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hs8)
          simp [Slice.setSlice!, Slice.length]
        · simp at hs8
      obtain ⟨⟨_, sum2, s9⟩, _, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
      refine ⟨?_, rfl, rfl⟩
      rw [hview2 (back3 s9) (hback3_len s9), hback3_len s9, ht_len]
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
      exact ⟨ht_len, rfl, rfl⟩

private theorem list_setSlice_getElem?_outside {α : Type} (l r : List α) (i p : Nat)
    (hout : p < i ∨ i + r.length ≤ p) :
    (l.setSlice! i r)[p]? = l[p]? := by
  unfold List.setSlice!
  set m := min r.length (l.length - i)
  have hm_r : m ≤ r.length := Nat.min_le_left _ _
  have hm_l : m ≤ l.length - i := Nat.min_le_right _ _
  by_cases hil : i ≤ l.length
  · have htl : (l.take i).length = i := List.length_take_of_le hil
    have hrl : (r.take m).length = m := List.length_take_of_le hm_r
    rcases hout with hlt | hge
    · rw [List.getElem?_append_left (by simp [htl]; omega),
        List.getElem?_append_left (by rw [htl]; exact hlt),
        List.getElem?_take_of_lt hlt]
    · rw [List.getElem?_append_right (by simp [htl, hrl]; omega),
        List.getElem?_drop]
      congr 1
      simp only [List.length_append, htl, hrl]
      omega
  · have htl : l.take i = l := List.take_of_length_le (by omega)
    have hm0 : m = 0 := by omega
    have hdrop : l.drop i = [] := List.drop_eq_nil_of_le (by omega)
    simp [htl, hm0, hdrop]

/-- Under `RingWf` and `r.len + data.length ≤ capacity`, `ring.Ring.copy_into_free`
preserves not only capacity/`start`/`len` but also every live byte at
`(r.start + k) % capacity` for `k < r.len`. -/
theorem copy_into_free_preserves_live {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM)
    (r r' : ring.Ring B) (sum sum' : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hwf : RingWf lw r)
    (hroom : r.len.val + data.val.length ≤ (lw.view r.storage).length)
    (h : ring.Ring.copy_into_free bR bM r sum data = ok (r', sum')) :
    (lw.view r'.storage).length = (lw.view r.storage).length ∧
    r'.start = r.start ∧ r'.len = r.len ∧
    ∀ k, k < r.len.val →
      (lw.view r'.storage).val[(r.start.val + k) % (lw.view r.storage).length]? =
        (lw.view r.storage).val[(r.start.val + k) % (lw.view r.storage).length]? := by
  have ⟨hlen, hst, hrlen⟩ := copy_into_free_preserves_ring lw r r' sum sum' data h
  refine ⟨hlen, hst, hrlen, ?_⟩
  intro k hk
  unfold ring.Ring.copy_into_free at h
  rw [lw.as_ref, bind_ok] at h
  set st := lw.view r.storage
  set cap := st.length
  have hcap_pos : 0 < cap := by omega
  have hstart_lt : r.start.val < cap := hwf.2.2.1 hcap_pos
  have hcap_half : cap ≤ Usize.max / 2 := hwf.1
  have hcap_40 : 40 ≤ Usize.max := TcpLayerTopHandshakeRowSpecs.usize_max_ge_40
  have hdata_sz : data.val.length + 8 ≤ Usize.max := by omega
  by_cases hzero : ((Slice.len st = 0#usize) || (Slice.len data = 0#usize)) = true
  · simp only [hzero, ↓reduceIte] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
    rfl
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨i, hi, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hiv : i.val = r.start.val + r.len.val := TcpLayerArrive.add_ok _ _ _ hi
    obtain ⟨at', hat, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hatv : at'.val = if r.start.val + r.len.val < cap then r.start.val + r.len.val
        else r.start.val + r.len.val - cap := by
      unfold ring.wrap at hat
      by_cases hlt : i < Slice.len st
      · simp only [hlt, ↓reduceIte] at hat
        obtain rfl := TcpLayerScoreboard.ok_inj hat
        have hlt' : r.start.val + r.len.val < cap := by
          have : i.val < (Slice.len st).val := by scalar_tac
          simpa [Slice.len_val, hiv] using this
        simp only [hlt', ↓reduceIte, hiv]
      · simp only [hlt, ↓reduceIte] at hat
        have hge' : ¬ (r.start.val + r.len.val < cap) := by
          intro hc; apply hlt
          have : i.val < (Slice.len st).val := by simpa [Slice.len_val, hiv] using hc
          scalar_tac
        simp only [hge', ↓reduceIte]
        have hsub := (TcpLayerArrive.sub_ok _ _ _ hat).2
        simpa [Slice.len_val, hiv] using hsub
    obtain ⟨i1, hi1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hi1v : i1.val = cap - at'.val := by
      have := (TcpLayerArrive.sub_ok _ _ _ hi1).2
      simpa [Slice.len_val] using this
    obtain ⟨first, hfirst, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hfirstv : first.val = min data.val.length (cap - at'.val) := by
      split at hfirst
      · rename_i hlt
        obtain rfl := TcpLayerScoreboard.ok_inj hfirst
        have : data.val.length < cap - at'.val := by
          have h1 : (Slice.len data).val < i1.val := by scalar_tac
          simpa [Slice.len_val, hi1v] using h1
        simp [Slice.len_val]; omega
      · rename_i hge
        obtain rfl := TcpLayerScoreboard.ok_inj hfirst
        have : ¬ data.val.length < cap - at'.val := by
          intro hc; apply hge
          have h1 : (Slice.len data).val < i1.val := by simpa [Slice.len_val, hi1v] using hc
          scalar_tac
        omega
    obtain ⟨s1, hs1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hs1l : s1.val.length = first.val := by
      obtain ⟨s1', hs1', -, hs1l'⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := first } data
          (by change first.val ≤ data.val.length; omega))
      rw [Slice.index_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain rfl := TcpLayerScoreboard.ok_inj hs1
      exact hs1l'
    obtain ⟨⟨s2, back0⟩, hmut0, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨back0', hmut0', hview0⟩ := lw.as_mut r.storage
    rw [hmut0'] at hmut0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hmut0)
    obtain ⟨i2, hi2, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hi2v : i2.val = at'.val + first.val := TcpLayerArrive.add_ok _ _ _ hi2
    obtain ⟨⟨s3, back1⟩, hs3, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    have hs3_facts : s3.val.length = first.val ∧
        (∀ x : Slice U8, (back1 x).val = st.val.setSlice! at'.val x.val) := by
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at hs3
      split at hs3
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hs3)
        refine ⟨?_, fun x => by simp [Slice.from_val, st]⟩
        have hstlen : (lw.view r.storage).val.length = cap := rfl
        have hc2 : i2.val ≤ st.val.length := by
          have : i2.val ≤ (Slice.len st).val := by scalar_tac
          simpa [Slice.len_val] using this
        simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop,
          hi2v, st, Slice.length]
        omega
      · simp at hs3
    obtain ⟨⟨_, sum1, s4⟩, hc1, h⟩ := TcpLayerScoreboard.bind_ok_inv h
    obtain ⟨p1, hp1, -, -, hs4v⟩ := ok_of_spec
      (CodecMeaning.copy_spec sum s1 s3 (by rw [hs1l, hs3_facts.1]) (by rw [hs1l]; omega))
    rw [hc1] at hp1
    obtain rfl := TcpLayerScoreboard.ok_inj hp1
    have hs4l : s4.val.length = first.val := by rw [hs4v, hs1l]
    have hback1_len : (back1 s4).length = cap := by
      change (back1 s4).val.length = cap
      rw [hs3_facts.2 s4, List.length_setSlice!]
    have ht_view : lw.view (back0' (back1 s4)) = back1 s4 := hview0 (back1 s4) hback1_len
    set p := (r.start.val + k) % cap
    have hp_out1 : p < at'.val ∨ at'.val + s4.val.length ≤ p := by
      rw [hs4l]
      by_cases hwrap : r.start.val + r.len.val < cap
      · simp only [hwrap, ↓reduceIte] at hatv
        have hp_eq : p = r.start.val + k := Nat.mod_eq_of_lt (by omega)
        left; omega
      · simp only [hwrap, ↓reduceIte] at hatv
        by_cases hk1 : r.start.val + k < cap
        · have hp_eq : p = r.start.val + k := Nat.mod_eq_of_lt hk1
          right; omega
        · have hp_eq : p = r.start.val + k - cap := by
            show (r.start.val + k) % cap = r.start.val + k - cap
            have h1 : (r.start.val + k) % cap = ((r.start.val + k - cap) + cap) % cap := by
              congr 1; omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          left; omega
    have hlive1 : (lw.view (back0' (back1 s4))).val[p]? = st.val[p]? := by
      rw [ht_view, hs3_facts.2 s4]
      exact list_setSlice_getElem?_outside st.val s4.val at'.val p hp_out1
    split at h
    · rename_i hlt_fc
      have hfc_lt : first.val < data.val.length := by
        have : first.val < (Slice.len data).val := by scalar_tac
        simpa [Slice.len_val] using this
      obtain ⟨s5, hs5, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      have hs5l : s5.val.length = data.val.length - first.val := by
        simp only [Slice.index_SliceIndexRangeUsizeSliceInst,
          core.slice.index.SliceIndexRangeUsizeSlice.index] at hs5
        split at hs5
        · obtain rfl := TcpLayerScoreboard.ok_inj hs5
          simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop,
            Slice.len_val, Slice.length]
          omega
        · simp at hs5
      obtain ⟨⟨s7, back2⟩, hmut2, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain ⟨back2', hmut2', hview2⟩ := lw.as_mut (back0' (back1 s4))
      rw [hmut2'] at hmut2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hmut2)
      obtain ⟨i3, hi3, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      have hi3v : i3.val = data.val.length - first.val := by
        have := (TcpLayerArrive.sub_ok _ _ _ hi3).2
        simpa [Slice.len_val] using this
      obtain ⟨⟨s8, back3⟩, hs8, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      have hs8_facts : s8.val.length = data.val.length - first.val ∧
          (∀ x : Slice U8, (back3 x).val = (back1 s4).val.setSlice! 0 x.val) := by
        simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at hs8
        split at hs8
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hs8)
          refine ⟨?_, fun x => by rw [ht_view]; simp [Slice.from_val]⟩
          have hc' : i3.val ≤ (back1 s4).val.length := by
            have : i3.val ≤ (Slice.len (lw.view (back0' (back1 s4)))).val := by scalar_tac
            simpa [Slice.len_val, ht_view] using this
          simp only [Slice.slice, Slice.from_val, List.slice, List.length_take, List.length_drop,
            Nat.sub_zero, hi3v, ht_view]
          omega
        · simp at hs8
      obtain ⟨⟨_, sum2, s9⟩, hc2, h⟩ := TcpLayerScoreboard.bind_ok_inv h
      obtain ⟨p2, hp2, -, -, hs9v⟩ := ok_of_spec
        (CodecMeaning.copy_spec sum1 s5 s8 (by rw [hs5l, hs8_facts.1]) (by rw [hs5l]; omega))
      rw [hc2] at hp2
      obtain rfl := TcpLayerScoreboard.ok_inj hp2
      have hs9l : s9.val.length = data.val.length - first.val := by rw [hs9v, hs5l]
      have hback3_len : (back3 s9).length = (lw.view (back0' (back1 s4))).length := by
        change (back3 s9).val.length = (lw.view (back0' (back1 s4))).val.length
        rw [hs8_facts.2 s9, List.length_setSlice!, ht_view]
      obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
      rw [hview2 (back3 s9) hback3_len, hs8_facts.2 s9]
      have hp_out2 : p < 0 ∨ 0 + s9.val.length ≤ p := by
        right
        rw [Nat.zero_add, hs9l]
        by_cases hwrap : r.start.val + r.len.val < cap
        · simp only [hwrap, ↓reduceIte] at hatv
          have hp_eq : p = r.start.val + k := Nat.mod_eq_of_lt (by omega)
          omega
        · simp only [hwrap, ↓reduceIte] at hatv
          omega
      rw [list_setSlice_getElem?_outside (back1 s4).val s9.val 0 p hp_out2, ← ht_view]
      exact hlive1
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj h)
      exact hlive1

end TcpLayerTopHandshakeTrace
