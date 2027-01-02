import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AgreedSame
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.AgreedSame.Rtt.Rules
import TcpLayer.Lemmas.AgreedSame.User.Common
import TcpLayer.Lemmas.AgreedSame.User.Timers
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Fields.CrossingOurFinSeqNone
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Sack.Newest
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # The SYN-RECEIVED crossing SYN,ACK: the record's log after it

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: the crossing
SYN,ACK a SYN-RECEIVED row awaits is answered with an ACK and not processed
(`.replyAck`), but it is the peer's handshake SYN,ACK (`crossingSynAck`): it
joins the peer's SYNs (`peerSyns_snoc_crossing`) and may complete the
Timestamps and window scaling negotiation. From then on the record's last log
is read under the `Agreed` value `a'` the SYN,ACK completes; on the log before
it `a'` and the old value read the same (`Same`).

`CrossingLogFacts`: what the log after the arrival needs of the decision and
of the log before. Under them, every group of log observers the arrival
keeps, read under `a'` (`Obs.KeptTo` from the log before under its own
`Agreed` to `crossingInc inc a' x m`): `crossingKept`, `crossingKept_keptTo`.
The groups the arrival changes (the owed replies, the peer's SYNs, the
timestamp state, the congestion, ECN and Karn fields) are left to the row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataArriveRfcCore
open TcpLayerTopAgreedSameBase (Same)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc crossingInc_entries crossingInc_proto)
open TcpLayerTopHandshakeSynSentCrossingFields (crossingInc_agreed)
open TcpLayerTopDataGeneralProcEvs (procEv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCrossingRowLog

theorem crossingInc_log (inc : Inc Msg) (a' : Agreed) (x : Rx) (m : RecvMore) :
    (crossingInc inc a' x m).log = inc.log ++ [.entry (.received x m)] := by
  show inc.carried ++ (inc.own ++ [.entry (.received x m)]) =
    (inc.carried ++ inc.own) ++ [.entry (.received x m)]
  rw [List.append_assoc]

/-! ## The peer's SYNs -/

private theorem peerSyns_snoc_aux (p : List Event) (x : Rx) (f : List Event × Event → Option Segment)
    (syn syn' : Option Segment) (hsyn : syn' = syn)
    (hlast : [(p, Event.received x)].findSome? f = some x.seg)
    (hfs : ∀ pe s, f pe = some s → s.isSynAck = true)
    (hpa : ([syn, (withPrefix p).findSome? f].filterMap id).any (·.isSynAck) = false) :
    [syn', ((withPrefix p).findSome? f).or ([(p, Event.received x)].findSome? f)].filterMap id =
      [syn, (withPrefix p).findSome? f].filterMap id ++ [x.seg] := by
  rw [hsyn]
  cases hfsm : (withPrefix p).findSome? f with
  | none =>
    rw [hlast]
    cases syn <;> rfl
  | some s =>
    exfalso
    obtain ⟨pe, -, hpe⟩ := List.exists_of_findSome?_eq_some hfsm
    have hs := hfs pe s hpe
    rw [hfsm] at hpa
    cases syn <;> simp [hs] at hpa

/-- The first crossing SYN,ACK joins the peer's SYNs (RFC 7323 section 3.2):
no SYN,ACK counted before it. -/
theorem peerSyns_snoc_crossing (p : List Event) (x : Rx) (hne : x.d.action ≠ .process)
    (hc : crossingSynAck p x = true) (hsa : x.seg.isSynAck = true) :
    peerSyns (p ++ [.received x]) = peerSyns p ++ [x.seg] := by
  have h1 : (x.d.action == .process) = false := beq_false_of_ne hne
  have hpa : (peerSyns p).any (·.isSynAck) = false := by
    have h := TcpProtoSpec.Progress.crossingSynAck_eq_peerSyns p x
    rw [hc] at h
    cases hany : (peerSyns p).any (·.isSynAck)
    · rfl
    · rw [hany] at h
      simp at h
  unfold peerSyns at hpa ⊢
  rw [rxs_snoc_received, withPrefix_snoc, List.find?_append, List.findSome?_append]
  refine peerSyns_snoc_aux p x _ _ _ ?_ ?_ ?_ hpa
  · simp [h1]
  · simp [hsa, hc]
  · intro pe s h
    rcases pe with ⟨q, e⟩
    cases e with
    | received r =>
      simp only at h
      split at h
      · rename_i hcond
        simp only [Option.some.injEq] at h
        subst h
        exact ((Bool.and_eq_true _ _).mp hcond).1
      · cases h
    | _ => simp at h

/-! ## What the log after the arrival needs -/

/-- The decision and the log before it: an ACK owed, not processed; the
peer's handshake SYN,ACK (`crossingSynAck`); the log's receive state taken
from the row it was read against; the two `Agreed` values reading the log
the same; the flight within half the sequence space. -/
structure CrossingLogFacts (inc : Inc Msg) (a' : Agreed) (x : Rx) (rs : ReceiveState) : Prop where
  act : x.d.action = .replyAck
  same : Same inc.agreed a' inc.proto
  cross : crossingSynAck inc.proto x = true
  synAck : x.seg.isSynAck = true
  rcv : receiveState inc.agreed inc.proto = some rs
  queued : x.d.queued = rs.queued
  rcvNxt : x.d.rcvNxt = rs.next
  peer : (peerSyn inc.proto).isSome = true
  flt : (sndState inc.agreed inc.proto).iss.isSome = true →
    ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648

section
variable {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore} {rs : ReceiveState}

theorem CrossingLogFacts.ne (F : CrossingLogFacts inc a' x rs) : x.d.action ≠ .process := by
  rw [F.act]; decide

theorem CrossingLogFacts.nonProc (F : CrossingLogFacts inc a' x rs) :
    IsNonProcessReply x.d.action := Or.inl F.act

theorem CrossingLogFacts.same_entries (F : CrossingLogFacts inc a' x rs) :
    Same inc.agreed a' (proj (entries inc.log)) := F.same

theorem CrossingLogFacts.rcv' (F : CrossingLogFacts inc a' x rs) :
    receiveState a' (inc.proto ++ [.received x]) = some rs := by
  rw [receiveState_snoc_nonProcess a' inc.proto x rs F.ne
    (by rw [← TcpLayerTopAgreedSameBase.receiveState_agreed_same _ _ _ F.same]; exact F.rcv)
    F.queued]

theorem CrossingLogFacts.snd' (F : CrossingLogFacts inc a' x rs) :
    sndState a' (inc.proto ++ [.received x]) = sndState inc.agreed inc.proto := by
  rw [sndState_snoc_nonProcess a' inc.proto x F.ne,
    TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _ F.same]

theorem CrossingLogFacts.phase' (F : CrossingLogFacts inc a' x rs) :
    phase a' (inc.proto ++ [.received x]) = phase inc.agreed inc.proto := by
  rw [phase_snoc_nonProcess a' inc.proto x F.ne,
    TcpLayerTopAgreedSameUserCommon.phase_same _ _ F.same]

theorem CrossingLogFacts.established' (F : CrossingLogFacts inc a' x rs) :
    established a' (inc.proto ++ [.received x]) = established inc.agreed inc.proto := by
  rw [established_snoc_nonProcess a' inc.proto x F.ne,
    TcpLayerTopAgreedSameUserCommon.established_same _ _ F.same]

theorem CrossingLogFacts.peerSyns' (F : CrossingLogFacts inc a' x rs) :
    peerSyns (inc.proto ++ [.received x]) = peerSyns inc.proto ++ [x.seg] :=
  peerSyns_snoc_crossing inc.proto x F.ne F.cross F.synAck

end

/-! ## The groups the arrival keeps -/

/-- The groups of log observers the crossing SYN,ACK keeps under `a'`. -/
def crossingKept : List Obs :=
  [.names, .awaits, .live, .obl, .bytesSent, .phase, .calls, .released, .stateFlags, .snd, .streams,
    .rcv, .sentAcks, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .settingsRead, .newest]

section
variable {nm : Nat} {l : List (CallsEv Msg)} {inc : Inc Msg} {a' : Agreed} {x : Rx} {m : RecvMore}
  {rs : ReceiveState}

theorem crossingKept_keptTo (F : CrossingLogFacts inc a' x rs) :
    ∀ o ∈ crossingKept, o.KeptTo deviceMtu nm l inc (l ++ [procEv nm inc.pair x m])
      (crossingInc inc a' x m) := by
  have hne := F.ne
  have hnp := F.nonProc
  have hS := F.same
  have hent := crossingInc_entries inc a' x m
  have hpro := crossingInc_proto inc a' x m
  have hlog := crossingInc_log inc a' x m
  have hobs := settings_observers_snoc_rx tcpEndpointConfig (entries inc.log) x m hnp
  have hstr := stream_calls_snoc_rx a' (entries inc.log) x m
  have hrr := retrans_rto_snoc_nonProcess tcpEndpointConfig.rto a' (entries inc.log) x m hne
  have hrs' := F.rcv'
  have hrs0 : receiveState a' inc.proto = some rs := by
    rw [← TcpLayerTopAgreedSameBase.receiveState_agreed_same _ _ _ hS]; exact F.rcv
  intro o ho
  simp only [crossingKept, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- names
    intro n hn
    simp only [toHostLog_append, names_append]
    exact List.mem_append_left _ hn
  · -- awaits
    simp only [Obs.KeptTo, keptOf, toHostLog_append, procEv, toHostLog]
    exact awaitsAt_snoc_nonOpen nm nm (toHostLog l) _ rfl
  · -- live
    simp only [Obs.KeptTo, keptOf]
    refine ⟨fun h => ?_, fun _ => ?_, fun _ => ?_, fun h => ?_, fun h => ?_⟩
    · show ended (crossingInc inc a' x m).proto = false
      rw [hpro, ended_snoc_nonProcessReply _ _ hnp]; exact h
    · show awaitingRstClose (crossingInc inc a' x m).proto = false
      rw [hpro]; exact awaitingRstClose_snoc_nonProcessReply _ _ hnp
    · show pendingAbort a' (crossingInc inc a' x m).proto = false
      rw [hpro]; exact pendingAbort_snoc_rx _ _ _
    · rw [hent, hobs.2.2.2.2.2.2.2.2.2.2.2]; exact h
    · show connectionLive a' (entries (crossingInc inc a' x m).log) inc.start.isReopened = true
      rw [hent, connectionLive_snoc_nonProcessReply _ _ _ _ _ hnp,
        ← TcpLayerTopAgreedSameUserCommon.connectionLive_same _ _ F.same_entries]
      exact h
  · -- obl
    simp only [Obs.KeptTo, keptOf]
    intro h
    show NoPendingEndpointObligations tcpEndpointConfig a' (entries (crossingInc inc a' x m).log)
      inc.start.isReopened
        ((crossingInc inc a' x m).own.any Ev.isRebuilt)
    rw [hent]
    have hS' : sndState a' (proj (entries inc.log)) = sndState inc.agreed inc.proto :=
      (TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _ hS).symm
    refine noPendingEndpointObligations_snoc_nonProcessReply _ a' _ _ x m hnp
      (by rw [hS']; exact F.flt) ?_
    exact TcpLayerTopAgreedSame.noPendingEndpointObligations_agreed_same _ _ _ _ F.same_entries (by exact_flag h)
  · -- bytesSent
    simp only [Obs.KeptTo, keptOf]
    intro t
    show bytesSent (crossingInc inc a' x m).proto t = bytesSent inc.proto t
    rw [hpro, bytesSent_snoc_rx]
  · -- phase
    simp only [Obs.KeptTo, keptOf]
    show phase a' (crossingInc inc a' x m).proto = phase inc.agreed inc.proto
    rw [hpro]; exact F.phase'
  · -- calls
    simp only [Obs.KeptTo, keptOf]
    rw [hent, hlog, listens_snoc_rx]
    exact ⟨hobs.2.2.2.2.2.2.2.2.2.1, rfl, hobs.2.2.2.2.2.2.2.2.2.2.1, hobs.1, hobs.2.1, hobs.2.2.1,
      hobs.2.2.2.1, hobs.2.2.2.2.1, hobs.2.2.2.2.2.1, hobs.2.2.2.2.2.2.1, hobs.2.2.2.2.2.2.2.1,
      hobs.2.2.2.2.2.2.2.2.1⟩
  · -- released
    simp only [Obs.KeptTo, keptOf]
    rw [hlog]
    exact TcpLayerLogReleased.releasedIn_snoc_entry _ _ (fun _ h => by cases h)
  · -- stateFlags
    simp only [Obs.KeptTo, keptOf]
    have hst := state_flags_snoc_nonProcess_gen a' inc.proto x hne (fun rs h => by
      rw [hrs0] at h; obtain rfl := Option.some.inj h; exact F.queued)
    show timeWait a' (crossingInc inc a' x m).proto = timeWait inc.agreed inc.proto ∧
      closing a' (crossingInc inc a' x m).proto = closing inc.agreed inc.proto ∧
      lastAck a' (crossingInc inc a' x m).proto = lastAck inc.agreed inc.proto ∧
      ourFinAcked a' (crossingInc inc a' x m).proto = ourFinAcked inc.agreed inc.proto
    rw [hpro, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2,
      ← TcpLayerTopAgreedSameEventCommon.timeWait_agreed _ _ hS,
      ← TcpLayerTopAgreedSameEventCommon.closing_agreed _ _ hS,
      ← TcpLayerTopAgreedSameEventCommon.lastAck_agreed _ _ hS,
      ← TcpLayerTopAgreedSameEventCommon.ourFinAcked_agreed _ _ hS]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · -- snd
    simp only [Obs.KeptTo, keptOf]
    show sndState a' (crossingInc inc a' x m).proto = sndState inc.agreed inc.proto ∧
      ourFinSeq (crossingInc inc a' x m).proto = ourFinSeq inc.proto ∧
      (∀ y, sentBefore a' (crossingInc inc a' x m).proto y = sentBefore inc.agreed inc.proto y) ∧
      ackedStreamOffset a' (crossingInc inc a' x m).proto = ackedStreamOffset inc.agreed inc.proto ∧
      maxOfferedEdge a' (crossingInc inc a' x m).proto = maxOfferedEdge inc.agreed inc.proto
    rw [hpro]
    refine ⟨F.snd', ourFinSeq_snoc_rx _ _, fun y => ?_, ?_, ?_⟩
    · rw [sentBefore_snoc_nonProcess a' _ x y hne,
        ← TcpLayerTopAgreedSameUserCommon.sentBefore_same _ _ hS]
    · rw [ackedStreamOffset_snoc_nonProcess a' _ x hne,
        ← TcpLayerTopAgreedSameUserCommon.ackedStreamOffset_same _ _ hS]
    · rw [TcpLayerEdge.maxOfferedEdge_not_processed hne,
        ← TcpLayerTopAgreedSameEventTrace.maxOfferedEdge_agreed _ _ hS]
  · -- streams
    simp only [Obs.KeptTo, keptOf]
    show sendStream (entries (crossingInc inc a' x m).log) = sendStream (entries inc.log) ∧ _
    rw [hent, crossingInc_agreed]
    refine ⟨hstr.1, hstr.2.1, ?_, hstr.2.2.2, urgentEndOffset_snoc_rx _ _ _⟩
    rw [hstr.2.2.1, ← TcpLayerTopAgreedSameUserCommon.sentNew_same _ _ F.same_entries]
  · -- rcv
    simp only [Obs.KeptTo, keptOf]
    show receiveState a' (crossingInc inc a' x m).proto = receiveState inc.agreed inc.proto ∧ _
    rw [crossingInc_agreed, hpro, hrs', F.rcv]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [peerFinSeq_snoc_nonProcess a' _ x rs hne hrs0 F.queued,
        ← TcpLayerTopAgreedSameUserCommon.peerFinSeq_same _ _ hS]
    · rw [rcvUpOffset_snoc_nonProcess a' _ x hne,
        ← TcpLayerTopAgreedSameUserCommon.rcvUpOffset_same _ _ hS]
    · rw [rcvdData_snoc_nonProcess a' _ x rs hne hrs0 F.queued,
        ← TcpLayerTopAgreedSameUserCommon.rcvdData_same _ _ hS]
    · rw [peerOctets_snoc_nonProcess a' _ x rs hne hrs0 F.queued,
        ← TcpLayerTopAgreedSameUserCommon.peerOctets_same _ _ hS]
    · rw [acceptedBytes_snoc_nonProcess a' _ x hne,
        ← TcpLayerTopAgreedSameUserCommon.acceptedBytes_same _ _ hS]
    · rw [recvOctets_snoc_nonProcess a' _ x rs hne hrs0 F.queued,
        ← TcpLayerTopAgreedSameUserCommon.recvOctets_same _ _ hS]
  · -- sentAcks
    simp only [Obs.KeptTo, keptOf]
    show receiveState a' (crossingInc inc a' x m).proto = receiveState inc.agreed inc.proto ∧ _
    rw [crossingInc_agreed, hpro, hrs', F.rcv]
    have hsa : sentAcks a' inc.proto = sentAcks inc.agreed inc.proto :=
      (TcpLayerTopAgreedSameBase.sentAcks_agreed_same _ _ _ hS).symm
    refine ⟨rfl, fun n e hn hok => ?_, fun window offered =>
      (offered.agreed (hrs0.trans F.rcv.symm) hsa).unmoved (fun _ is => ?_) (peerSyn_snoc_nonProcess _ _ hne)
        (hrs'.trans hrs0.symm)⟩
    swap
    · rw [hrs0] at is
      obtain rfl := Option.some.inj is
      exact F.rcvNxt
    obtain ⟨rs0, hrs, hnx⟩ := hn
    obtain rfl := Option.some.inj hrs
    obtain ⟨hs1, hs2⟩ := hok
    unfold SentAcksOk
    simp only [sentAcks_snoc_rx, hsa, F.peer, ↓reduceIte, F.rcvNxt, hnx]
    refine ⟨?_, ?_⟩
    · intro w hw y hle hin
      simp only [List.mem_filterMap] at hw
      obtain ⟨sa, hsa0, hrw⟩ := hw
      obtain ⟨hw1, hw2⟩ := hs2 sa hsa0 w hrw
      rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at hin ⊢
      change decide ((y - w.1).toNat < w.2) = true at hin
      change decide ((y - UInt32.ofNat n).toNat < e - n) = true
      rw [hw1] at hin
      simp only [decide_eq_true_eq] at hin ⊢
      omega
    · intro sa hsa0 w hrw
      simp only [List.mem_filterMap] at hsa0
      obtain ⟨sa0, hsa1, hrw0⟩ := hsa0
      obtain ⟨hsa1', hsa2'⟩ := hs2 sa0 hsa1 sa hrw0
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
  · -- rxProc
    simp only [Obs.KeptTo, keptOf]
    show (rxs (crossingInc inc a' x m).proto).filter _ = _ ∧ _
    rw [hpro]
    exact ⟨rxs_process_snoc_nonProcess _ _ hne, rxs_process_ack_snoc_nonProcess _ _ hne⟩
  · -- alive
    simp only [Obs.KeptTo, keptOf]
    show keepAlivesUnanswered a' (entries (crossingInc inc a' x m).log) =
      keepAlivesUnanswered inc.agreed (entries inc.log) ∧ _
    rw [crossingInc_agreed, hent, hpro, keepAlivesUnanswered_snoc_nonProcess a' _ x hne,
      lastKeepAliveTime_snoc_nonProcess a' _ x hne, probesAnswered_snoc_nonProcess a' _ x hne,
      ← TcpLayerTopAgreedSameRttFns.keepAlivesUnanswered_same _ _ F.same_entries,
      ← TcpLayerTopAgreedSameRttFns.lastKeepAliveTime_same _ _ F.same_entries,
      ← TcpLayerTopAgreedSameRttFns.probesAnswered_same _ _ hS]
    exact ⟨rfl, rfl, rfl⟩
  · -- rto
    simp only [Obs.KeptTo, keptOf]
    show rtoAfter tcpEndpointConfig.rto a' (entries (crossingInc inc a' x m).log) = _ ∧ _
    rw [crossingInc_agreed, hent, hrr.2.2.2.1, ← TcpLayerTopAgreedSameRttFns.rtoAfter_same _ _ _ F.same_entries]
    refine ⟨rfl, ?_, fun y => ?_⟩
    · rw [TcpLayerRtoWhole.wholeRto_same hrr.2.2.2.1 (by simp [Entry.isRtt])]
      exact (TcpLayerRtoWhole.wholeRto_congr fun _ head => TcpLayerTopAgreedSameRttFns.rtoAfter_same _ _ _
        (TcpLayerTopAgreedSameRttFns.same_proj_prefix head F.same_entries)).symm
    rw [hrr.2.2.2.2, ← TcpLayerTopAgreedSameRttFns.lastSend_same _ _ _ F.same_entries]
  · -- stall
    simp only [Obs.KeptTo, keptOf]
    have hS' : sndState a' (proj (entries inc.log)) = sndState inc.agreed (proj (entries inc.log)) :=
      (TcpLayerTopAgreedSameBase.sndState_agreed_same _ _ _ hS).symm
    show sndState a' (proj (entries (crossingInc inc a' x m).log)) =
      sndState inc.agreed (proj (entries inc.log)) ∧ _
    rw [crossingInc_agreed, hent]
    refine ⟨by rw [proj_snoc_received]; exact F.snd', fun y hout => ?_⟩
    have hout' : outstanding (sndState a' (proj (entries inc.log))) y = true := by rw [hS']; exact hout
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · rw [hrr.1 y hout', ← TcpLayerTopAgreedSameUserTimers.stalledSince_same _ _ F.same_entries]
    · have hsndA : sndState a' (proj (entries inc.log ++ [Entry.received x m])) =
          sndState a' (proj (entries inc.log)) := by
        rw [TcpLayerTopDataRfcRx.proj_snoc_received]; exact F.snd'.trans hS'.symm
      rw [TcpLayerTopInv.rtoProbeSince_snoc_received_np a' _ x m y hne hsndA (hrr.2.1 y hout')]
      exact TcpLayerTopInv.rtoProbeSince_congr
        (TcpLayerTopAgreedSameUserTimers.deferredRtoOrigin_same _ _ F.same_entries).symm
        (TcpLayerTopAgreedSameUserTimers.probeTransmissions_same _ _ F.same_entries y).symm
    · have hsndA : sndState a' (proj (entries inc.log ++ [Entry.received x m])) =
          sndState a' (proj (entries inc.log)) := by
        rw [TcpLayerTopDataRfcRx.proj_snoc_received]; exact F.snd'.trans hS'.symm
      exact TcpLayerTopFrame.sameR1Stall_snoc_of_stall (hrr.2.2.1 y k hout')
        (fun r mm e hp => hne ((Entry.received.inj e).1 ▸ hp.2))
        (by unfold earliestOutstanding; rw [hsndA])
        (TcpLayerTopFrame.deferredRtoOrigin_snoc_rx_np a' _ x m hne hsndA) (fun _ => hrr.1 y hout')
        ((TcpLayerTopAgreedSameRttRules.sameR1Stall_same _ _ F.same_entries y k _).mp hk)
  · -- pfx
    exact ⟨[.received x m], hent⟩
  · -- pathRoom
    simp only [Obs.KeptTo, keptOf]
    intro h e he t n hen
    rw [hpro, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact h e he t n hen
    · rcases hen with h1 | h1 <;> cases h1
  · -- settingsRead
    simp only [Obs.KeptTo, keptOf]
    rw [hent]
    exact settingsReads_append_noSettings _ _ _ _ _ _ (by simp [Entry.setting])
  · -- newest
    simp only [Obs.KeptTo, keptOf]
    intro y h
    rw [hpro, TcpLayerTopSackNewest.newestOctet_snoc_unprocessed _ _ x hne] at h
    cases h
end

#print axioms peerSyns_snoc_crossing
#print axioms crossingKept_keptTo

end TcpLayerTopHandshakeSynRecvCrossingRowLog
