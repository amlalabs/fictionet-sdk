import CodecMeaning
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive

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

theorem tcpLocalConfigOf_timestamps (receiveBytes : Usize) (key : Std.Array U8 32#usize) :
    (tcpLocalConfigOf receiveBytes key).timestampsForNew = tcpEndpointConfig.timestampsForNew :=
  rfl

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
        fun i t0 hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi,
        fun pe hpe => by
          simp only [tr, prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hpe
          rcases hpe with h | h | h <;> (rw [h]; trivial)⟩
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
        rcases hfin with rfl | rfl | rfl <;> exact absurd hc.2 (by decide)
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
        fun i x m hi => by match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi, ?_, ?_⟩
      swap
      · intro i t hi
        match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
      intro _ _ _ pe hpe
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
      rcases hfin with rfl | rfl | rfl <;> exact absurd hi.2 (by decide)
  · intro h; simp [tr, Entry.closeCall] at h
  · intro _; exact hend
  · intro i t0 y hi; match i with | 0 | 1 | 2 | _ + 3 => simp [tr] at hi
  · intro _ _ _ _ _ _ _; exact Or.inr hend

end TcpLayerTopHandshakeTrace
