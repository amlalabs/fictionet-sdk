import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.WindowProbesKept
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Obs.End
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Trace.ConnRstAfter
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.ClosuresKeptOne
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Log.ReleasedKept

/-! # Event classes of the frame (`TcpLayerTopFrameEvents`)

## The Karn field across an event that sends no stream octets

`karn_sync` quantifies over the indices of the endpoint log: the RTT sample
in flight is a segment sent once (`sentOnce`), and with Timestamps off every
segment sent once and still outstanding is followed by an RTT sample, a loss
or timer event, or a retransmission. An event appended to the log that is
not a send of stream octets (`NotStreamSend`: an arrival, a reset, a report,
a timer event) adds no index any of these quantify over and keeps every
witness at its index, so `karn_kept_snoc` keeps the group `karnF`; the two
event classes get it as `rxQuiet_karn` and `txQuiet_karn`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- The endpoint entry `e` appended to `tr` is no send of stream octets. -/
def NotStreamSend (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg) : Prop :=
  ∀ z mz, e = .sent z mz → streamSend a (proj tr) z.seg = false

/-- An index of `l ++ [e]` holding a send of stream octets is an index of `l`. -/
private theorem lt_of_snoc_send {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    (he : NotStreamSend a tr e) {k : Nat} {z : Tx} {mz : SendMore}
    (hk : (tr ++ [e])[k]? = some (.sent z mz))
    (hss : streamSend a (proj ((tr ++ [e]).take k)) z.seg = true) : k < tr.length := by
  have hlt : k < (tr ++ [e]).length := (List.getElem?_eq_some_iff.mp hk).1
  simp only [List.length_append, List.length_singleton] at hlt
  by_contra hge
  have hkl : k = tr.length := by omega
  subst hkl
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    Option.some.injEq] at hk
  rw [List.take_left' rfl] at hss
  rw [he z mz hk] at hss
  cases hss

/-- An event that sends no stream octets keeps the Karn field for every row. -/
theorem karn_kept_snoc {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {e : Entry Msg}
    (he : NotStreamSend inc.agreed (entries inc.log) e) :
    Obs.karnF.Kept deviceMtu nm l inc l' [.entry e] := by
  simp only [Obs.Kept, keptOf]
  intro Bf Rn bR bM eR eM lwB lwE row h
  have hent : entries (Inc.appendOwn inc [.entry e]).log = entries inc.log ++ [e] := by
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
  dsimp only [Fld.holds, appendOwn_agreed] at h ⊢
  rw [hent]
  intro hft
  obtain ⟨hk1, hk2⟩ := h hft
  refine ⟨fun hact_k => ?_, fun hoff hfa i s n hilt hi hck hss hso y hy1 hy2 hocc => ?_⟩
  · obtain ⟨h1, h2, i, s, n, hilt, hi, ht, hss, hso, hocc⟩ := hk1 hact_k
    refine ⟨h1, h2, i, s, n, by simp; omega, by rw [getElem?_snoc_lt hilt]; exact hi, ht,
      by rw [take_snoc_of_le (Nat.le_of_lt hilt)]; exact hss, ?_, hocc⟩
    intro j hjlt hji z mz hj hss' y hy hall
    have hjlt' : j < (entries inc.log).length := lt_of_snoc_send he hj hss'
    rw [getElem?_snoc_lt hjlt'] at hj
    rw [take_snoc_of_le (Nat.le_of_lt hjlt')] at hss'
    exact hso j hjlt' hji z mz hj hss' y hy (fun l0 hl1 hl2 => by
      have := hall l0 hl1 hl2
      rwa [take_snoc_of_le (by omega)] at this)
  · have hlt_i : i < (entries inc.log).length := lt_of_snoc_send he hi hss
    rw [getElem?_snoc_lt hlt_i] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt_i)] at hss
    have hso0 : sentOnce inc.agreed (entries inc.log) i s := by
      intro j hjlt hji z mz hj hss' y0 hy0 hall
      exact hso j (by simp; omega) hji z mz (by rw [getElem?_snoc_lt hjlt]; exact hj)
        (by rw [take_snoc_of_le (Nat.le_of_lt hjlt)]; exact hss') y0 hy0 (fun l0 hl1 hl2 => by
          rw [take_snoc_of_le (by omega)]; exact hall l0 hl1 hl2)
    rcases hk2 hoff hfa i s n hlt_i hi (karnCookie_prefix hck) hss hso0 y hy1 hy2 hocc with
      ⟨k, t1, r, hik, hkl, hk⟩ | ⟨k, e0, hik, hkl, hk, hmatch_e⟩
    · exact Or.inl ⟨k, t1, r, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk⟩
    · refine Or.inr ⟨k, e0, hik, by simp; omega, by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
      cases e0 with
      | sent z mz => rw [take_snoc_of_le (Nat.le_of_lt hkl)]; exact hmatch_e
      | _ => exact hmatch_e

/-- An arrival keeps the Karn field. -/
theorem rxQuiet_karn {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {x : Rx}
    {m : RecvMore} : Obs.karnF.Kept deviceMtu nm l inc l' [.entry (.received x m)] :=
  karn_kept_snoc (fun _ _ h => by cases h)

/-- A reset keeps the Karn field. -/
theorem txQuiet_karn {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {x : Tx}
    {m : SendMore} (hq : TcpLayerTopHandshakeSynRecvRstObs.QuietRst x) :
    Obs.karnF.Kept deviceMtu nm l inc l' [.entry (.sent x m)] :=
  karn_kept_snoc (fun z mz h => by
    injection h with hz _
    subst hz
    exact TcpLayerTopHandshakeSynRecvRstObs.streamSend_quiet _ x hq _)

end TcpLayerTopFrame


/-! ## Event class: an arrival TCP does not process

`RxQuiet a p x`: the arrival `x` on a log with protocol events `p` is not
processed and is answered with at most an ACK or a reset (`replyAck`,
`dropSilent`, `replyRst`), names the receive queue and RCV.NXT as they are,
and is no crossing SYN,ACK. RFC 9293 §3.10.7.4 gives these answers to an
unacceptable segment, an unacceptable ACK and a segment out of the window.

`rxQuiet_kept`: appending `.received x m` to the record's own events keeps
every group in `rxKept`. Not kept, in general: the owed replies and the
endpoint obligations (an ACK or a reset is now owed), the timestamp state
(TS.Recent may move), ECN (an ECE may be owed), the ACK allowance, and the
LISTEN facts.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataArriveRfcCore (IsNonProcessReply sndState_snoc_nonProcess
  receiveState_snoc_nonProcess receiveState_snoc_nonProcess_none peerFinSeq_snoc_nonProcess_gen
  sentAcks_snoc_rx passiveOpen_snoc_nonProcess bytesSent_snoc_rx rxs_process_ack_snoc_nonProcess
  rxs_process_snoc_nonProcess rcvUpOffset_snoc_nonProcess keepAlivesUnanswered_snoc_nonProcess
  lastKeepAliveTime_snoc_nonProcess probesAnswered_snoc_nonProcess urgentEndOffset_snoc_rx
  ackedStreamOffset_snoc_nonProcess retrans_rto_snoc_nonProcess ended_snoc_nonProcessReply
  awaitingRstClose_snoc_nonProcessReply pendingAbort_snoc_rx peerSyn_snoc_nonProcess
  peerSyns_snoc_nonProcess crossingAckSeen_snoc_nonProcess crossingSyns_snoc_nonProcess
  established_snoc_nonProcess ourFinSeq_snoc_rx phase_snoc_nonProcess
  state_flags_snoc_nonProcess_gen sentBefore_snoc_nonProcess rcvdData_snoc_nonProcess
  acceptedBytes_snoc_nonProcess recvOctets_snoc_nonProcess peerOctets_snoc_nonProcess
  stream_calls_snoc_rx settings_observers_snoc_rx listens_snoc_rx
  connectionLive_snoc_nonProcessReply)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- An arrival not processed, answered with at most an ACK or a reset. -/
structure RxQuiet (a : Agreed) (p : List Event) (x : Rx) : Prop where
  act : x.d.action = .replyAck ∨ x.d.action = .dropSilent ∨ x.d.action = .replyRst
  queued : ∀ rs, receiveState a p = some rs → x.d.queued = rs.queued
  rcvNxt : ∀ rs, receiveState a p = some rs → x.d.rcvNxt = rs.next
  noCross : crossingSynAck p x = false

/-- The groups an arrival of `RxQuiet` keeps. -/
def rxKept : List Obs :=
  [.closures, .live, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd, .streams, .rcv, .sentAcks,
    .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .karnF, .settingsRead, .windowProbes, .newest]

theorem RxQuiet.ne_process {a : Agreed} {p : List Event} {x : Rx} (hx : RxQuiet a p x) :
    x.d.action ≠ .process := by
  rcases hx.act with h | h | h <;> rw [h] <;> decide

/-- The receive state, with no receive state before the arrival as well. -/
theorem receiveState_snoc_rxQuiet {a : Agreed} {p : List Event} {x : Rx} (hx : RxQuiet a p x) :
    receiveState a (p ++ [.received x]) = receiveState a p := by
  cases hrs : receiveState a p with
  | none => exact receiveState_snoc_nonProcess_none a p x hx.ne_process hrs
  | some rs => exact receiveState_snoc_nonProcess a p x rs hx.ne_process hrs (hx.queued rs hrs)

theorem recvOctets_snoc_rxQuiet {a : Agreed} {p : List Event} {x : Rx} (hx : RxQuiet a p x) :
    recvOctets a (p ++ [.received x]) = recvOctets a p := by
  cases hrs : receiveState a p with
  | none =>
    unfold recvOctets
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change recvOctetStep a (recvOctets a p) (p, .received x) = recvOctets a p
    simp only [recvOctetStep, receiveState_snoc_nonProcess_none a p x hx.ne_process hrs]
  | some rs => exact recvOctets_snoc_nonProcess a p x rs hx.ne_process hrs (hx.queued rs hrs)

theorem rcvdData_snoc_rxQuiet {a : Agreed} {p : List Event} {x : Rx} (hx : RxQuiet a p x) :
    rcvdData a (p ++ [.received x]) = rcvdData a p := by
  cases hrs : receiveState a p with
  | none =>
    unfold rcvdData
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.map_append, List.sum_append]
    simp [hrs, receiveState_snoc_nonProcess_none a p x hx.ne_process hrs]
  | some rs => exact rcvdData_snoc_nonProcess a p x rs hx.ne_process hrs (hx.queued rs hrs)

/-- The user-call observers across an arrival of `RxQuiet`. -/
theorem settings_snoc_rxQuiet {a : Agreed} {p : List Event} {x : Rx} (hx : RxQuiet a p x)
    (cfg : EndpointConfig) (tr : List (Entry Msg)) (m : RecvMore) :
    nagleOn cfg (tr ++ [.received x m]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.received x m]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.received x m]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.received x m]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.received x m]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.received x m]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.received x m]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.received x m]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.received x m]) = openedPassively tr ∧
    listening (tr ++ [.received x m]) = listening tr ∧
    (tr ++ [Entry.received x m]).any Entry.closeCall = tr.any Entry.closeCall ∧
    (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  by_cases hrst : x.d.action = .replyRst
  · exact TcpLayerTopHandshakeSynRecvRstRx.settings_observers_snoc_replyRst cfg tr x m hrst
  · have hr : IsNonProcessReply x.d.action := by
      rcases hx.act with h | h | h
      exacts [Or.inl h, Or.inr h, absurd h hrst]
    exact settings_observers_snoc_rx cfg tr x m hr

/-- An arrival of `RxQuiet` keeps every group in `rxKept`. -/
theorem rxQuiet_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {x : Rx}
    {m : RecvMore} (hx : RxQuiet inc.agreed inc.proto x) :
    ∀ o ∈ rxKept, o.Kept deviceMtu nm l inc l' [.entry (.received x m)] := by
  have hne := hx.ne_process
  have hp : (Inc.appendOwn inc [.entry (.received x m)]).proto = inc.proto ++ [.received x] := by
    show proj (entries (Inc.appendOwn inc [.entry (.received x m)]).log) = _
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
    exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received _ x m
  have hrecv := receiveState_snoc_rxQuiet hx
  intro o ho
  cases o <;> simp [rxKept] at ho
  case closures => exact TcpLayerTopStreamClosed.closures_kept_one hne
  case windowProbes =>
    exact windowProbes_kept_snoc (by simp [ProbeQuiet, hne])
      (by rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]; exact sndState_snoc_nonProcess _ _ _ hne)
      (settings_snoc_rxQuiet hx tcpEndpointConfig (entries inc.log) m).2.2.2.2.2.1
  all_goals simp only [Obs.Kept, keptOf, hp, appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
  case settingsRead =>
    exact settingsReads_append_noSettings _ _ _ _ _ _ (by simp [Entry.setting])
  case live =>
    have habort : ∀ tr : List (Entry Msg),
        (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall :=
      fun tr => (settings_snoc_rxQuiet hx tcpEndpointConfig tr m).2.2.2.2.2.2.2.2.2.2.2
    rw [habort]
    by_cases hrst : x.d.action = .replyRst
    · exact ⟨fun e => by
          rw [TcpLayerTopHandshakeSynRecvRstRx.ended_snoc_replyRst_rx _ _ hrst]; exact e,
        fun _ => TcpLayerTopHandshakeSynRecvRstRx.awaitingRstClose_snoc_replyRst_rx _ _ hrst,
        fun _ => pendingAbort_snoc_rx _ _ _, id, fun e => by
          rw [TcpLayerTopHandshakeSynRecvRstRx.connectionLive_snoc_replyRst _ _ _ _ _ hrst]
          exact e⟩
    · have hr : IsNonProcessReply x.d.action := by
        rcases hx.act with h | h | h
        exacts [Or.inl h, Or.inr h, absurd h hrst]
      exact ⟨fun e => by rw [ended_snoc_nonProcessReply _ _ hr]; exact e,
        fun _ => awaitingRstClose_snoc_nonProcessReply _ _ hr,
        fun _ => pendingAbort_snoc_rx _ _ _, id, fun e => by
          rw [connectionLive_snoc_nonProcessReply _ _ _ _ _ hr]; exact e⟩
  case bytesSent => exact fun t => bytesSent_snoc_rx _ _ t
  case phase => exact phase_snoc_nonProcess _ _ _ hne
  case calls =>
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ :=
      settings_snoc_rxQuiet hx tcpEndpointConfig (entries inc.log) m
    exact ⟨s10, listens_snoc_rx _ x m, s11, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  case released => released_kept
  case syns =>
    refine ⟨TcpLayerTopDataRfcRx.ourSyns_snoc_received _ _,
      peerSyns_snoc_nonProcess _ _ hne hx.noCross, peerSyn_snoc_nonProcess _ _ hne,
      passiveOpen_snoc_nonProcess _ _ hne, crossingSyns_snoc_nonProcess _ _ hne, ?_,
      established_snoc_nonProcess _ _ _ hne⟩
    unfold crossingOptionsSettled
    rw [crossingAckSeen_snoc_nonProcess _ _ hne, TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      peerSyns_snoc_nonProcess _ _ hne hx.noCross]
  case stateFlags => exact state_flags_snoc_nonProcess_gen _ _ _ hne hx.queued
  case snd =>
    exact ⟨sndState_snoc_nonProcess _ _ _ hne, ourFinSeq_snoc_rx _ _,
      fun y => sentBefore_snoc_nonProcess _ _ _ y hne, ackedStreamOffset_snoc_nonProcess _ _ _ hne,
      TcpLayerEdge.maxOfferedEdge_not_processed hne⟩
  case streams =>
    obtain ⟨a1, a2, a3, a4⟩ := stream_calls_snoc_rx inc.agreed (entries inc.log) x m
    exact ⟨a1, a2, a3, a4, urgentEndOffset_snoc_rx _ x m⟩
  case rcv =>
    have hro := recvOctets_snoc_rxQuiet hx
    exact ⟨hrecv, peerFinSeq_snoc_nonProcess_gen _ _ _ hne hx.queued,
      rcvUpOffset_snoc_nonProcess _ _ _ hne, rcvdData_snoc_rxQuiet hx,
      by unfold peerOctets; rw [hro], acceptedBytes_snoc_nonProcess _ _ _ hne, hro⟩
  case sentAcks =>
    refine ⟨hrecv, fun n e hn hok => ?_, fun window offered => ?_⟩
    swap
    · exact offered.unmoved hx.rcvNxt (peerSyn_snoc_nonProcess _ _ hne) hrecv
    obtain ⟨rs, hrs, hnx⟩ := hn
    have hrx : x.d.rcvNxt = UInt32.ofNat n := (hx.rcvNxt rs hrs).trans hnx
    unfold SentAcksOk at hok ⊢
    obtain ⟨hsa1, hsa2⟩ := hok
    rw [sentAcks_snoc_rx]
    refine ⟨fun w hw y hle hin => ?_, fun sa hsa w hrw => ?_⟩
    · by_cases hps : (peerSyn inc.proto).isSome = true
      · simp only [hps, ↓reduceIte, List.mem_filterMap] at hw
        obtain ⟨sa, hsa, hrw⟩ := hw
        rw [hrx] at hrw
        obtain ⟨hw1, hw2⟩ := hsa2 sa hsa w hrw
        rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
        change decide ((y - w.1).toNat < w.2) = true at hin
        change decide ((y - UInt32.ofNat n).toNat < e - n) = true
        rw [hw1] at hin
        simp only [decide_eq_true_eq] at hin ⊢
        omega
      · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hw
        exact hsa1 w hw y hle hin
    · by_cases hps : (peerSyn inc.proto).isSome = true
      · simp only [hps, ↓reduceIte, List.mem_filterMap] at hsa
        obtain ⟨sa0, hsa0, hrw0⟩ := hsa
        rw [hrx] at hrw0
        obtain ⟨hsa1', hsa2'⟩ := hsa2 sa0 hsa0 sa hrw0
        unfold remainingWindow at hrw
        rw [hsa1'] at hrw
        have hle_self : le32 (UInt32.ofNat n) (UInt32.ofNat n) = true := by simp [le32]
        have hsub_self : (UInt32.ofNat n - UInt32.ofNat n).toNat = 0 := by
          change ((UInt32.ofNat n).toBitVec - (UInt32.ofNat n).toBitVec).toNat = 0
          simp
        simp only [hle_self, ↓reduceIte, hsub_self, Nat.sub_zero] at hrw
        by_cases hpos : 0 < sa.2
        · simp only [hpos, ↓reduceIte] at hrw
          injection hrw with hw_eq
          subst hw_eq
          exact ⟨rfl, hsa2'⟩
        · simp only [hpos, ↓reduceIte] at hrw
          cases hrw
      · simp only [hps, Bool.false_eq_true, ↓reduceIte] at hsa
        exact hsa2 sa hsa w hrw
  case rxProc => exact ⟨rxs_process_snoc_nonProcess _ _ hne, rxs_process_ack_snoc_nonProcess _ _ hne⟩
  case alive =>
    exact ⟨keepAlivesUnanswered_snoc_nonProcess _ _ _ hne,
      lastKeepAliveTime_snoc_nonProcess _ _ _ hne, probesAnswered_snoc_nonProcess _ _ _ hne⟩
  case rto =>
    obtain ⟨-, -, -, r4, r5⟩ :=
      retrans_rto_snoc_nonProcess tcpEndpointConfig.rto inc.agreed (entries inc.log) x m hne
    exact ⟨r4, TcpLayerRtoWhole.wholeRto_same r4 (by simp [Entry.isRtt]), r5⟩
  case stall =>
    obtain ⟨r1, r2, r3, -, -⟩ :=
      retrans_rto_snoc_nonProcess tcpEndpointConfig.rto inc.agreed (entries inc.log) x m hne
    have hsnd : sndState inc.agreed (proj (entries inc.log ++ [Entry.received x m])) =
        sndState inc.agreed (proj (entries inc.log)) := by
      rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
      exact sndState_snoc_nonProcess _ _ _ hne
    exact ⟨hsnd, fun y hy => ⟨r1 y hy,
      TcpLayerTopInv.rtoProbeSince_snoc_received_np _ _ x m y hne hsnd (r2 y hy),
      fun k hk => TcpLayerTopFrame.sameR1Stall_snoc_of_stall (r3 y k hy)
        (fun r mm e hp => hne ((Entry.received.inj e).1 ▸ hp.2))
        (by unfold earliestOutstanding; rw [hsnd])
        (TcpLayerTopFrame.deferredRtoOrigin_snoc_rx_np _ _ x m hne hsnd)
        (fun _ => r1 y hy) hk⟩⟩
  case pfx => exact ⟨[.received x m], rfl⟩
  case karnF => exact rxQuiet_karn
  case newest =>
    intro y h
    rw [TcpLayerTopSackNewest.newestOctet_snoc_unprocessed _ _ x hne] at h
    cases h
  case pathRoom =>
    intro hpr e he t n hpm
    rcases List.mem_append.mp he with he | he
    · exact hpr e he t n hpm
    · simp only [List.mem_singleton] at he
      subst he
      rcases hpm with h | h <;> cases h

end TcpLayerTopFrame


/-! ## Event classes: a reset sent, and quiet call-log events

`TxQuiet a p x`: the sent segment `x` is an `<RST>` (`QuietRst`: no SYN,
FIN, data or ECT mark) that holds every queued position, sent when no
RST close is awaited, and that answers a reset owed (so no abort is pending
after it: RFC 9293 §3.10.7.4, "form a reset segment ... and send it").

`txQuiet_kept`: appending `.sent x m` keeps every group in `txKept`. Not
kept, in general: the owed replies (the owed reset is sent), the endpoint
obligations, ECN, and the LISTEN facts.

`hostQuiet_kept`: call-log events whose host events are non-OPEN events of
the record (`NonOpenOf`) keep the record names and the record's awaited bound.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- A bare `<RST>` sent that answers a reset owed. -/
structure TxQuiet (a : Agreed) (p : List Event) (x : Tx) : Prop where
  quiet : QuietRst x
  held : ∀ q, receiveState a p = some q → ∀ y ∈ q.queued, x.loc.held y = true ∨ q.fin = some y
  noAwait : awaitingRstClose p = false
  answers : pendingAbort a (p ++ [.sent x]) = false

/-- The groups a reset of `TxQuiet` keeps. -/
def txKept : List Obs :=
  [.closures, .live, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd, .streams, .rcv, .sentAcks,
    .ts, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .ackAllowance, .karnF, .settingsRead, .windowProbes,
    .newest, .invalidAckAt]

/-- A reset of `TxQuiet` keeps every group in `txKept`. -/
theorem txQuiet_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {x : Tx}
    {m : SendMore} (hx : TxQuiet inc.agreed inc.proto x) :
    ∀ o ∈ txKept, o.Kept deviceMtu nm l inc l' [.entry (.sent x m)] := by
  have hq := hx.quiet
  have hp : (Inc.appendOwn inc [.entry (.sent x m)]).proto = inc.proto ++ [.sent x] := by
    show proj (entries (Inc.appendOwn inc [.entry (.sent x m)]).log) = _
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
    exact TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent _ x m
  have hrs : receiveState inc.agreed (inc.proto ++ [.sent x]) = receiveState inc.agreed inc.proto :=
    TcpLayerTopHandshakeSynRecvRstObs.receiveState_snoc_quiet inc.agreed inc.proto x hx.held
  have hset := TcpLayerTopHandshakeSynRecvRstObsEnd.settings_observers_snoc_quiet
    (tr := entries inc.log) (x := x) (m := m) (hq := hq) (cfg := tcpEndpointConfig)
    (hnar := hx.noAwait)
  have hrr := TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log) (x := x) (m := m) (hq := hq) (p := tcpEndpointConfig.rto)
  intro o ho
  cases o <;> simp [txKept] at ho
  case closures => exact TcpLayerTopStreamClosed.closures_kept_one trivial
  case windowProbes =>
    exact windowProbes_kept_snoc (isWindowProbe_false_of_reset hq.rst)
      (by
        rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
        exact TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed _ x hq)
      hset.2.2.2.2.2.1
  all_goals simp only [Obs.Kept, keptOf, hp, appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
  case settingsRead =>
    exact settingsReads_append_noSettings _ _ _ _ _ _ (by simp [Entry.setting])
  case live =>
    refine ⟨fun e => ?_, fun _ => TcpLayerTopHandshakeSynRecvRstTrace.awaitingRstClose_snoc_sent _ _,
      fun _ => hx.answers, fun e => by rw [hset.2.2.2.2.2.2.2.2.2.2.2]; exact e, fun e => ?_⟩
    · rw [TcpLayerTopTimersSendRfc.ended_snoc_sent, e, hx.noAwait]; rfl
    · rw [TcpLayerTopHandshakeSynRecvRstObsEnd.connectionLive_snoc_quiet (a := inc.agreed)
        (tr := entries inc.log) (x := x) (m := m) (hq := hq) (reopened := inc.start.isReopened)
        (hnar := hx.noAwait)]
      exact e
  case bytesSent =>
    exact fun t => TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (p := inc.proto) (x := x)
      (hq := hq) t
  case phase => exact TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet inc.agreed inc.proto x hq
  case calls =>
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := hset
    exact ⟨s10, TcpLayerTopHandshakeSynRecvRstObsEnd.listens_snoc_sent (x := x) (m := m) inc.log,
      s11, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  case released => released_kept
  case syns =>
    exact ⟨TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet inc.proto x hq,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent _ _, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent _ _,
      TcpLayerTopHandshakeSynRecvRstObs.passiveOpen_snoc_quiet inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.crossingOptionsSettled_snoc_quiet inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet inc.agreed inc.proto x hq⟩
  case stateFlags =>
    exact TcpLayerTopHandshakeSynRecvRstObs.state_flags_snoc_quiet inc.agreed inc.proto x hq hrs
  case snd =>
    exact ⟨TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.ourFinSeq_snoc_quiet inc.proto x hq,
      fun y => TcpLayerTopHandshakeSynRecvRstObs.sentBefore_snoc_quiet inc.agreed inc.proto x hq y,
      TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet inc.agreed inc.proto x hq,
      TcpLayerEdge.maxOfferedEdge_not_received (fun _ h => nomatch h)⟩
  case streams =>
    obtain ⟨a1, a2, a3, a4⟩ := TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet
      (a := inc.agreed) (tr := entries inc.log) (x := x) (m := m) (hq := hq)
    exact ⟨a1, a2, a3, a4,
      TcpLayerTopHandshakeSynRecvRstObsEnd.urgentEndOffset_snoc_sent (tr := entries inc.log)
        (x := x) (m := m)⟩
  case rcv =>
    exact ⟨hrs, TcpLayerTopHandshakeSynRecvRstObs.peerFinSeq_snoc_quiet inc.agreed inc.proto x hrs,
      TcpLayerTopHandshakeSynRecvRstObs.rcvUpOffset_snoc_quiet inc.agreed inc.proto x,
      TcpLayerTopHandshakeSynRecvRstObs.rcvdData_snoc_quiet inc.agreed inc.proto x,
      TcpLayerTopHandshakeSynRecvRstObs.peerOctets_snoc_quiet inc.agreed inc.proto x hrs,
      TcpLayerTopHandshakeSynRecvRstObs.acceptedBytes_snoc_quiet inc.agreed inc.proto x,
      TcpLayerTopHandshakeSynRecvRstObs.recvOctets_snoc_quiet inc.agreed inc.proto x hrs⟩
  case sentAcks =>
    refine ⟨hrs, fun n e _ hok => ?_, fun window offered => offered.reset hq.rst hq.syn hrs⟩
    unfold SentAcksOk at hok ⊢
    rw [TcpLayerTopHandshakeSynRecvRstObs.sentAcks_snoc_quiet inc.agreed inc.proto x hq]
    exact hok
  case ts =>
    rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet inc.agreed inc.proto x hq]
    refine ⟨fun h => by rw [Option.isSome_map]; exact h, fun tc' htc' => ?_⟩
    obtain ⟨tc, htc, rfl⟩ := Option.map_eq_some_iff.mp htc'
    exact ⟨tc, htc, rfl, rfl, rfl, rfl⟩
  case rxProc =>
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    exact ⟨rfl, rfl⟩
  case alive =>
    obtain ⟨k1, k2⟩ :=
      TcpLayerTopHandshakeSynRecvRstObs.keepAlive_observers_snoc_quiet inc.agreed x hq (entries inc.log) m
    exact ⟨k1, k2, TcpLayerTopHandshakeSynRecvRstObs.probesAnswered_snoc_quiet _ _ _ hq⟩
  case rto =>
    obtain ⟨-, -, -, -, r5, r6⟩ := hrr
    exact ⟨r5, TcpLayerRtoWhole.wholeRto_same r5 (by simp [Entry.isRtt]), r6⟩
  case stall =>
    obtain ⟨r1, r2, -, r4, -, -⟩ := hrr
    have hsnd : sndState inc.agreed (proj (entries inc.log ++ [Entry.sent x m])) =
        sndState inc.agreed (proj (entries inc.log)) := by
      rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
      exact TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed _ x hq
    have plain : isWindowProbe inc.agreed (entries inc.log) x.seg = false := isWindowProbe_false_of_reset hq.rst
    have horigin : deferredRtoOrigin inc.agreed (entries inc.log ++ [Entry.sent x m]) =
        deferredRtoOrigin inc.agreed (entries inc.log) :=
      deferredRtoOrigin_snoc_plain _ _ x m plain
    refine ⟨hsnd, fun y hy => ⟨r1 y hy, TcpLayerTopInv.rtoProbeSince_snoc_sent _ _ x m y plain (r2 y hy),
      fun k hk => TcpLayerTopFrame.sameR1Stall_snoc_of_stall (r4 y k hy) (fun _ _ e => nomatch e)
        (by unfold earliestOutstanding; rw [hsnd]) horigin (fun _ => r1 y hy) hk⟩⟩
  case pfx => exact ⟨[.sent x m], rfl⟩
  case karnF => exact txQuiet_karn hq
  case newest =>
    intro y h
    rwa [TcpLayerTopSackNewest.newestOctet_snoc_nonrx _ _ _ rfl] at h
  case pathRoom =>
    intro hpr e he t n hpm
    rcases List.mem_append.mp he with he | he
    · exact hpr e he t n hpm
    · simp only [List.mem_singleton] at he
      subst he
      rcases hpm with h | h <;> cases h
  case ackAllowance =>
    exact TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet inc.agreed inc.proto x hq
  case invalidAckAt =>
    intro rb k
    exact TcpProtoSpec.invalidAckAt_snoc_nonReceived (tcpLocalConfigOf rb deviceMtu k) inc.agreed inc.proto
      (.sent x) (fun _ h => by cases h)

/-- A host event of record `nm` that is not an OPEN. -/
def NonOpenOf (nm : Nat) (he : HostEv Msg) : Prop :=
  ∃ tg : Tagged Msg, he = .conn nm tg ∧ tg.ev.isOpen = false

theorem awaitsAt_append_nonOpen {nm n : Nat} {L L2 : List (HostEv Msg)}
    (h : ∀ h0 ∈ L2, NonOpenOf nm h0) : awaitsAt n (L ++ L2) = awaitsAt n L := by
  induction L2 generalizing L with
  | nil => simp
  | cons a L2 ih =>
    obtain ⟨tg, rfl, hno⟩ := h a List.mem_cons_self
    rw [show L ++ HostEv.conn nm tg :: L2 = (L ++ [HostEv.conn nm tg]) ++ L2 by simp,
      ih (fun h0 hh0 => h h0 (List.mem_cons_of_mem _ hh0))]
    exact TcpLayerTopDataRfc.awaitsAt_snoc_nonOpen n nm L tg hno

/-- Call-log events whose host events are non-OPEN events of record `nm`
keep the record names and `nm`'s awaited bound. -/
theorem hostQuiet_kept {nm : Nat} {l evs : List (CallsEv Msg)} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (hq : ∀ h0 ∈ toHostLog evs, NonOpenOf nm h0) :
    ∀ o ∈ [Obs.names, Obs.awaits], o.Kept deviceMtu nm l inc (l ++ evs) sfx := by
  intro o ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl
  · simp only [Obs.Kept, keptOf]
    intro n hn
    rw [toHostLog_append, TcpLayerTopDataRfc.names_append]
    exact List.mem_append_left _ hn
  · simp only [Obs.Kept, keptOf]
    rw [toHostLog_append]
    exact awaitsAt_append_nonOpen hq

/-- A record's arrival of `RxQuiet` and the reset of `TxQuiet` that answers
it, logged by call-log events that are non-OPEN events of the record, keep
`rxKept`, the record names and the awaited bound. -/
theorem rxTx_kept {nm : Nat} {l evs : List (CallsEv Msg)} {inc : Inc Msg} {x : Rx}
    {mx : RecvMore} {tx : Tx} {mt : SendMore}
    (hrx : RxQuiet inc.agreed inc.proto x)
    (htx : TxQuiet inc.agreed (inc.proto ++ [.received x]) tx)
    (hq : ∀ h0 ∈ toHostLog evs, NonOpenOf nm h0) :
    ∀ o ∈ Obs.names :: Obs.awaits :: rxKept,
      o.Kept deviceMtu nm l inc (l ++ evs) [.entry (.received x mx), .entry (.sent tx mt)] := by
  have hp : (Inc.appendOwn inc [.entry (.received x mx)]).proto = inc.proto ++ [.received x] := by
    show proj (entries (Inc.appendOwn inc [.entry (.received x mx)]).log) = _
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
    exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received _ x mx
  have htx' : TxQuiet (Inc.appendOwn inc [.entry (.received x mx)]).agreed
      (Inc.appendOwn inc [.entry (.received x mx)]).proto tx := by
    rw [appendOwn_agreed, hp]; exact htx
  intro o ho
  rcases List.mem_cons.mp ho with rfl | ho
  · exact hostQuiet_kept hq _ (by simp)
  rcases List.mem_cons.mp ho with rfl | ho
  · exact hostQuiet_kept hq _ (by simp)
  have h1 := rxQuiet_kept (deviceMtu := deviceMtu) (nm := nm) (l := l) (l' := l) (m := mx) hrx o ho
  have h2 := txQuiet_kept (deviceMtu := deviceMtu) (nm := nm) (l := l) (l' := l ++ evs) (m := mt) htx' o (by
    revert ho; cases o <;> decide)
  exact Obs.Kept.trans o h1 h2

end TcpLayerTopFrame
