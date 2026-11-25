import TcpLayerTopFrameKarn
import TcpLayerTopHandshakeSynRecvRstRx
import TcpLayerTopCloseArriveOpenFinRfc

/-! # Event class: an arrival TCP does not process (`TcpLayerTopFrameRx`)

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
  sentAcks_snoc_rx passiveOpen_snoc_rx bytesSent_snoc_rx rxs_process_ack_snoc_nonProcess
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
  [.live, .bytesSent, .phase, .calls, .syns, .stateFlags, .snd, .streams, .rcv, .sentAcks,
    .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .karnF]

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
    ∀ o ∈ rxKept, o.Kept nm l inc l' [.entry (.received x m)] := by
  have hne := hx.ne_process
  have hp : (Inc.appendOwn inc [.entry (.received x m)]).proto = inc.proto ++ [.received x] := by
    show proj (entries (Inc.appendOwn inc [.entry (.received x m)]).log) = _
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
    exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received _ x m
  have hrecv := receiveState_snoc_rxQuiet hx
  intro o ho
  cases o <;> simp [rxKept] at ho <;>
    simp only [Obs.Kept, keptOf, hp, appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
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
  case syns =>
    refine ⟨TcpLayerTopDataRfcRx.ourSyns_snoc_received _ _,
      peerSyns_snoc_nonProcess _ _ hne hx.noCross, peerSyn_snoc_nonProcess _ _ hne,
      passiveOpen_snoc_rx _ _, crossingSyns_snoc_nonProcess _ _ hne, ?_,
      established_snoc_nonProcess _ _ _ hne⟩
    unfold crossingOptionsSettled
    rw [crossingAckSeen_snoc_nonProcess _ _ hne, TcpLayerTopDataRfcRx.ourSyns_snoc_received,
      peerSyns_snoc_nonProcess _ _ hne hx.noCross]
  case stateFlags => exact state_flags_snoc_nonProcess_gen _ _ _ hne hx.queued
  case snd =>
    exact ⟨sndState_snoc_nonProcess _ _ _ hne, ourFinSeq_snoc_rx _ _,
      fun y => sentBefore_snoc_nonProcess _ _ _ y hne, ackedStreamOffset_snoc_nonProcess _ _ _ hne⟩
  case streams =>
    obtain ⟨a1, a2, a3, a4⟩ := stream_calls_snoc_rx inc.agreed (entries inc.log) x m
    exact ⟨a1, a2, a3, a4, urgentEndOffset_snoc_rx _ x m⟩
  case rcv =>
    have hro := recvOctets_snoc_rxQuiet hx
    exact ⟨hrecv, peerFinSeq_snoc_nonProcess_gen _ _ _ hne hx.queued,
      rcvUpOffset_snoc_nonProcess _ _ _ hne, rcvdData_snoc_rxQuiet hx,
      by unfold peerOctets; rw [hro], acceptedBytes_snoc_nonProcess _ _ _ hne, hro⟩
  case sentAcks =>
    refine ⟨hrecv, fun n e hn hok => ?_⟩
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
    exact ⟨r4, r5⟩
  case stall =>
    obtain ⟨r1, r2, r3, -, -⟩ :=
      retrans_rto_snoc_nonProcess tcpEndpointConfig.rto inc.agreed (entries inc.log) x m hne
    refine ⟨?_, fun y hy => ⟨r1 y hy, r2 y hy, fun k hk => r3 y k hy hk⟩⟩
    rw [TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received]
    exact sndState_snoc_nonProcess _ _ _ hne
  case pfx => exact ⟨[.received x m], rfl⟩
  case karnF => exact rxQuiet_karn
  case pathRoom =>
    intro hpr e he t n hpm
    rcases List.mem_append.mp he with he | he
    · exact hpr e he t n hpm
    · simp only [List.mem_singleton] at he
      subst he
      rcases hpm with h | h <;> cases h

end TcpLayerTopFrame
