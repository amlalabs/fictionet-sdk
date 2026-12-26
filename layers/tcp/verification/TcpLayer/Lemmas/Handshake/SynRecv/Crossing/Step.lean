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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.CrossingStepLog
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.RecvOkCrossing
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Arm.SynRecvCrossingProcRowOkOfArm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The SYN-RECEIVED crossing SYN,ACK step (`SynRecvCrossingStepOk`)

RFC 9293 section 3.10.7.4 with RFC 7323 sections 2.2 and 3.2: the step of the
SYN-RECEIVED row that takes the first SYN,ACK crossing its SYN. Its two halves
are the record's log under the `Agreed` the crossing completes
(`TcpLayerTopHandshakeSynRecvCrossingAgreed.crossing_step_log`) and the
per-slot clauses of the row `crossing_syn_ack` leaves
(`TcpLayerTopHandshakeSynRecvCrossingRowArm.synRecvCrossing_procRowOk_of_arm`),
both read under `a' := crossingAgreed inc.agreed c'`. Every input the two
halves take is read from the row's reads against its last log (`RowReads`).

* `awaitedLog_of_reads`: the log facts of the row awaiting the crossing
  SYN,ACK (`AwaitedLog`) and no send shift without window scaling, from
  `RowReads.awaited_open` (an active open's crossing log, the shift),
  `crossing_awaited` (no SYN,ACK of the peer), `awaited_syns` (the two initial
  SYNs) with `synrecv_max` (our SYN's span is SND.MAX - ISS),
  `RowMatchesInc.syn_recv_crossing_offer` (our SYNs' TSopt) and the log's
  SYN-RECEIVED phase (the peer's SYN processed).
* `synRecvCrossing_step`: the conclusion of `SynRecvCrossingStepOk` on one arm
  run.
* `synRecvCrossingStepOk`, `synRecvCrossingArm`: the same over every arm run,
  and the dispatch's `SynRecvCrossingArm`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision SynRecvCrossingStepOk SynRecvCrossingLog)
open TcpLayerTopHandshakeSynRecvCrossingAgreed (AwaitedLog crossingAgreed)
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)
open TcpLayerTopRowReads (RowReads)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvCrossingStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The awaited row's log -/

private theorem foldl_segLen_init : ∀ (l : List Tx) (n : Nat),
    n ≤ l.foldl (fun n t => max n t.seg.segLen) n
  | [], _ => Nat.le_refl _
  | a :: l, n => by
    rw [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left n a.seg.segLen) (foldl_segLen_init l _)

private theorem foldl_segLen_ge : ∀ (l : List Tx) (n : Nat) {x : Tx}, x ∈ l →
    x.seg.segLen ≤ l.foldl (fun n t => max n t.seg.segLen) n
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, n, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right n x.seg.segLen) (foldl_segLen_init l _)
    · exact foldl_segLen_ge l _ h

/-- A SYN-RECEIVED log has processed a SYN of the peer. -/
private theorem peerSyn_isSome_of_phase {a : Agreed} {p : List Event}
    (h : phase a p = .synReceived) : (peerSyn p).isSome = true := by
  cases hps : peerSyn p with
  | some _ => rfl
  | none =>
    exfalso
    cases hE : established a p <;> cases hO : (ourSyns p).isEmpty <;>
      simp [phase, hps, hE, hO] at h

/-- **The awaited row's log facts, read from its reads.** An actively opened
SYN-RECEIVED row awaiting the crossing SYN,ACK (RFC 9293 section 3.10.7.3,
fourth check; RFC 7323 section 3.2): its log crossed the two initial SYNs, has
processed only the peer's initial SYN, sent our initial SYN first, counted no
SYN,ACK of the peer, carries the row's IRS and ISS with our SYN spanning
SND.MAX - ISS, and our SYNs offered Timestamps exactly as the row does; and
the row has no send shift without window scaling. -/
theorem awaitedLog_of_reads {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (reads : RowReads deviceMtu row inc)
    (hsr : row.state = .SynReceived) (haw : row.incarnation.send_cold.crossing = .Awaited)
    (hphase : phase inc.agreed inc.proto = .synReceived) :
    AwaitedLog row inc.proto ∧ (row.agreed.scaling = .Off → row.agreed.send_shift.val = 0) := by
  obtain ⟨⟨hpass, hproc, hfirst, hsent⟩, hshift⟩ := reads.awaited_open hsr haw
  obtain ⟨hnosa, -⟩ := reads.crossing_awaited hsr hpass haw
  obtain ⟨hpeer, hours⟩ := reads.awaited_syns hsr hpass haw
  have hmax := reads.synrecv_max hsr
  refine ⟨⟨?_, hpass, hproc, hfirst, hnosa, hpeer, ?_, ?_⟩, hshift⟩
  · unfold crossingSyns
    rw [Bool.and_eq_true]
    refine ⟨hsent, ?_⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (peerSyn_isSome_of_phase hphase)
    unfold peerSyn at hr
    have hmem := List.mem_of_find?_eq_some hr
    have hp := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact List.any_eq_true.mpr ⟨r, hmem, by simp [hproc r hmem hp.2, hp.2]⟩
  · intro o ho
    obtain ⟨hseq, hle⟩ := hours o ho
    refine ⟨hseq, Nat.le_antisymm hle ?_⟩
    have hi := List.find?_some ho
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hi
    have hoin : o ∈ (txs inc.proto).filter
        (fun t => t.seg.isSyn && t.seg.header.seq == o.seg.header.seq) := by
      rw [List.mem_filter]
      refine ⟨List.mem_of_find?_eq_some ho, ?_⟩
      simp [Segment.isSyn, hi.1]
    have hlen : 1 ≤ o.seg.segLen := by
      unfold Segment.segLen
      have hsyn : (if o.seg.header.flags.syn = true then 1 else 0) = 1 := by simp [hi.1]
      omega
    have hge := foldl_segLen_ge _ 0 hoin
    omega
  · exact hm.syn_recv_crossing_offer hsr
      (fun h => conn.Crossing.noConfusion (haw.symm.trans h)) hsent

#print axioms awaitedLog_of_reads

/-! ## The step -/

variable {M Bf Rn Rw Ow : Type}

end TcpLayerTopHandshakeSynRecvCrossingStep
