import TcpLayer.Lemmas.Handshake.DeviceMms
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Ring.CopyIntoFree
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Effect.User.UnspecifiedRemote
import TcpLayer.Effect.User.OpenActiveRefusal

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTrace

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

private theorem r2Ok_open_call {M : Type} (cfg : EndpointConfig) (a : Agreed)
    (t : Nat) (call : UserCall) : R2Ok cfg a ([.user t call] : List (Entry M)) := by
  have empty : R2Ok cfg a ([] : List (Entry M)) := by simp [R2Ok, prefixes, prefixesAux]
  exact empty.snoc_nonSend (e := .user t call) (fun _ _ impossible => nomatch impossible)
    ⟨fun _ _ hi => by simp at hi, fun _ _ hi => by rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> simp at hi⟩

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

theorem unspecified_remote_eq (n : fictionet_proto_tcp.segment.Network) :
    user.unspecified_remote n = ok (netOf n).remoteUnspecified := by
  cases n with
  | V4 s d =>
    unfold netOf Network.remoteUnspecified; simp only [TcpEffect.unspecified_remote_eq, TcpEffect.unspecifiedRemote]
    simp only [ok.injEq]
    have hd : d.bv.toNat = d.val := rfl
    rw [hd, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  | V6 s d =>
    unfold netOf Network.remoteUnspecified; simp only [TcpEffect.unspecified_remote_eq, TcpEffect.unspecifiedRemote]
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
  have hunsp : TcpEffect.unspecifiedRemote ends.network = (netOf ends.network).remoteUnspecified :=
    Result.ok_injective ((TcpEffect.unspecified_remote_eq _).symm.trans (unspecified_remote_eq _))
  have invalid : user.invalid_remote ends.network = ok (netOf ends.network).remoteGroup := by
    rw [TcpLayerUser.invalid_remote_eq ends.network]
    cases ends.network <;> rfl
  have hinv := Result.ok_injective ((TcpEffect.invalid_remote_eq ends.network).symm.trans invalid)
  simp only [TcpEffect.open_active_refusal_eq, TcpEffect.openActiveRefusal, hunsp, hinv] at href
  cases hst : c.state with
  | Closed | Listen =>
    simp only [hst] at href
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
    ValidTrace (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 a [] := by
  unfold ValidTrace
  have hmax : (tcpLocalConfigOf receiveBytes deviceMtu key).mmsR ≤ maxSegmentLen net := by
    exact (TcpLayerDeviceMms.config_bounds receiveBytes deviceMtu key net).2.1
  have hip : fixedHeaderLen ≤ ((tcpLocalConfigOf receiveBytes deviceMtu key).pathVersion net.version).initialPathLimit ∧
      ((tcpLocalConfigOf receiveBytes deviceMtu key).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net := by
    exact (TcpLayerDeviceMms.config_bounds receiveBytes deviceMtu key net).2.2
  refine ⟨?_, ?_, hmax, ?_, hip.1, hip.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp at hx
  · exact (TcpLayerDeviceMms.config_bounds receiveBytes deviceMtu key net).1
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
    ValidFinishedTrace (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 a [] := by
  refine ⟨validTrace_nil (deviceMtu := deviceMtu) receiveBytes key net a, rfl, rfl, ?_, ?_⟩
  · intro i r hi; simp at hi
  · intro h; simp [lastAck, timeWait, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs] at h

/-! ## `EndpointTraceUntimed` and `EndpointFinished` for fresh OPEN logs -/

/-- Fresh passive OPEN `[.user t (.openPassive la)]` is immediately
`EndpointFinished` (and hence `EndpointTraceUntimed` and `AckDeadlinesOk`). -/
theorem endpointFinished_openPassive_singleton {M : Type}
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t : Nat) (la : Option AddressesRoutes.Address)
    (hla : ∀ l, la = some l → net.localAddress = l) :
    EndpointFinished (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openPassive la)] : List (Entry M)) false := by
  have hproj : proj ([Entry.user t (.openPassive la)] : List (Entry M)) = [] := rfl
  have hvt := validTrace_nil (deviceMtu := deviceMtu) receiveBytes key net a
  have hvft := validFinishedTrace_nil (deviceMtu := deviceMtu) receiveBytes key net a
  have htr : EndpointTrace (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 tcpEndpointConfig a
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
    · constructor <;> intro pe hpe <;> simp only [prefixes, prefixesAux, List.mem_singleton] at hpe <;> subst hpe <;>
        trivial
    · intro i j t' _ hi; cases i <;> simp at hi
    · intro k t' r hk; cases k <;> simp at hk
    · intro i j s n x m _ _ hi; cases i <;> simp at hi
    · exact ⟨fun i j x m z n y _ hi => by cases i <;> simp at hi,
        fun i j x m z n _ hi => by cases i <;> simp at hi⟩
    · exact r2Ok_open_call _ _ _ _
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
        fun i t' e hi => by cases i <;> simp at hi,
        fun i t' n hi => by cases i <;> simp at hi⟩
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
        fun _ _ _ pe hpe => by simp [prefixes, prefixesAux] at hpe; subst pe; trivial,
        fun i _ close => by cases i <;> cases close⟩
  refine ⟨htr, by rw [hproj]; exact hvft, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i x m hi => by cases i <;> simp at hi,
      fun i t' c hi => by cases i <;> simp at hi,
      fun i x m hi => by cases i <;> simp at hi,
      fun i t' e hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi,
      fun i t' hi => by rcases hi with ⟨hi, -⟩ | ⟨hi, -⟩ <;> cases i <;> simp at hi,
      fun i t' y hi => by cases i <;> simp at hi,
      fun i x m hi => by cases i <;> simp at hi,
      fun i t' y hi => by cases i <;> simp at hi,
      fun i j s n x m _ hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi,
      fun i t' hi => by cases i <;> simp at hi⟩
  · intro h; simp [Entry.closeCall] at h
  · intro h; simp [Entry.abortCall] at h
  · intro i t' y hi; cases i <;> simp at hi
  · intro i t' hi; cases i <;> simp at hi
  · intro i t' l r hi; cases i <;> simp at hi

theorem endpointTraceUntimed_openPassive_singleton {M : Type}
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (t : Nat) (la : Option AddressesRoutes.Address)
    (hla : ∀ l, la = some l → net.localAddress = l) :
    EndpointTraceUntimed (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 tcpEndpointConfig a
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
    EndpointTraceUntimed (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 tcpEndpointConfig a
      ([Entry.user t (.openActive (some la) false none)] : List (Entry M)) false := by
  have hproj : proj ([Entry.user t (.openActive (some la) false none)] : List (Entry M)) = [] := rfl
  have hvt := ((validTrace_iff_untimed_and_ackDeadlines _ _ _ _ _ _).mp
    (validTrace_nil (deviceMtu := deviceMtu) receiveBytes key net a)).1
  refine ⟨?_, ?_, tcpEndpointConfig_valid, rfl, by rw [hproj]; exact hvt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp only [List.mem_singleton] at he; subst he; trivial
  · intro i j hij x y hx hy
    have hi : i < 1 := (List.getElem?_eq_some_iff.mp hx).1
    have hj : j < 1 := (List.getElem?_eq_some_iff.mp hy).1
    omega
  · intro pe hpe; simp only [prefixes, prefixesAux, List.mem_singleton] at hpe; subst hpe; trivial
  · constructor <;> intro pe hpe <;> simp only [prefixes, prefixesAux, List.mem_singleton] at hpe <;> subst hpe <;>
      trivial
  · intro i j t' _ hi; cases i <;> simp at hi
  · intro k t' r hk; cases k <;> simp at hk
  · intro i j s n x m _ _ hi; cases i <;> simp at hi
  · exact ⟨fun i j x m z n y _ hi => by cases i <;> simp at hi,
      fun i j x m z n _ hi => by cases i <;> simp at hi⟩
  · exact r2Ok_open_call _ _ _ _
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
      fun i t' e hi => by cases i <;> simp at hi,
      fun i t' n hi => by cases i <;> simp at hi⟩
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
      fun _ _ _ pe hpe => by simp [prefixes, prefixesAux] at hpe; subst pe; trivial,
      fun i _ close => by cases i <;> cases close⟩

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
  obtain ⟨back0', hmut0', hview0⟩ := lw.as_mut r.storage
  cases (TcpEffect.copy_into_free_effect bR bM r sum data _).mp h with
  | empty view zero => exact ⟨rfl, rfl, rfl⟩
  | @copy s pos at_ toEnd first stop part whole back into back1 n sum1 copied done view nonzero
      advance wrap after split source borrow stopAt target copy tail =>
    obtain ⟨hwhole, hback⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj (hmut0'.symm.trans borrow))
    subst hwhole hback
    have hback1_len : ∀ x : Slice U8, (back1 x).length = (lw.view r.storage).length := by
      intro x
      simp only [Slice.index_mut_SliceIndexRangeUsizeSliceInst,
        core.slice.index.SliceIndexRangeUsizeSlice.index_mut] at target
      split at target
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj target)
        simp [Slice.setSlice!, Slice.length]
      · simp at target
    have ht_len : (lw.view (back0' (back1 copied))).length = (lw.view r.storage).length := by
      rw [hview0 (back1 copied) (hback1_len copied)]; exact hback1_len copied
    cases tail with
    | whole fin => exact ⟨ht_len, rfl, rfl⟩
    | @wrapped part2 view2 back2 left into2 back3 n2 sum2 rest more source2 storage2 remaining2
        target2 copy2 =>
      obtain ⟨back2', hmut2', hview2⟩ := lw.as_mut (back0' (back1 copied))
      obtain ⟨hview2eq, hback2⟩ :=
        Prod.mk.inj (TcpLayerScoreboard.ok_inj (hmut2'.symm.trans storage2))
      subst hview2eq hback2
      have hback3_len : ∀ x : Slice U8,
          (back3 x).length = (lw.view (back0' (back1 copied))).length := by
        intro x
        simp only [Slice.index_mut_SliceIndexRangeToUsizeSliceInst,
          core.slice.index.SliceIndexRangeToUsizeSlice.index_mut] at target2
        split at target2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj target2)
          simp [Slice.setSlice!, Slice.length]
        · simp at target2
      refine ⟨?_, rfl, rfl⟩
      show (lw.view (back2' (back3 rest))).length = _
      rw [hview2 (back3 rest) (hback3_len rest), hback3_len rest, ht_len]

/-- Under `RingWf` and `r.len + data.length ≤ capacity`, `ring.Ring.copy_into_free`
preserves not only capacity/`start`/`len` but also every live byte at
`(r.start + k) % capacity` for `k < r.len`. -/
theorem copy_into_free_preserves_live {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM)
    (r r' : ring.Ring B) (sum sum' : fictionet_codec.checksum.Internet) (data : Slice U8)
    (hwf : RingWf lw r)
    (hroom : r.len.val + data.val.length ≤ r.size.val)
    (h : ring.Ring.copy_into_free bR bM r sum data = ok (r', sum')) :
    (lw.view r'.storage).length = (lw.view r.storage).length ∧
    r'.start = r.start ∧ r'.len = r.len ∧
    ∀ k, k < r.len.val →
      (lw.view r'.storage).val[(r.start.val + k) % r.size.val]? =
        (lw.view r.storage).val[(r.start.val + k) % r.size.val]? := by
  have ⟨hlen, hst, hrlen⟩ := copy_into_free_preserves_ring lw r r' sum sum' data h
  refine ⟨hlen, hst, hrlen, ?_⟩
  intro k hk
  have hcap_half : r.size.val ≤ Usize.max / 2 := hwf.sized.1
  have hcap_40 : 40 ≤ Usize.max := TcpLayerTopHandshakeRowSpecs.usize_max_ge_40
  have hdl : data.length = data.val.length := rfl
  obtain ⟨r2, sum2, hrun, -, -, -, -, -, hbytes, -⟩ :=
    TcpLayerTopDataRing.ring_copy_into_free_spec lw r sum data hwf (by omega) (by omega)
  rw [h] at hrun
  obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hrun)
  have hcap : 0 < r.size.val := by omega
  have stored : (lw.view r.storage).val.length = r.size.val := hwf.stored
  have hl : (lw.view r'.storage).val.length = r.size.val := hlen.trans stored
  have h1 := congrArg (fun l => l[k]?) hbytes
  simp only [TcpLayerTopDataRing.ringBytes, hst, hrlen] at h1
  rw [TcpLayerTopDataRing.ringSlice_getElem? (s := (lw.view r'.storage).val)
      (by rw [hl]; exact hcap) hk,
    TcpLayerTopDataRing.ringSlice_getElem? (stored.symm ▸ hcap) hk, hl, stored] at h1
  exact h1

end TcpLayerTopHandshakeTrace
