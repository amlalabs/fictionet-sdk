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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Fields.FSndSync
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Fields.FinalRowRowMatchesInc
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Log
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Native
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # The SYN-RECEIVED crossing SYN,ACK: `ProcRowOk` of the arm's final row

The second conjunct of `TcpLayerTopHandshakeSynRecvCrossingArm.SynRecvCrossingStepOk`:
on the marked run (the arm's premises), the row `crossing_syn_ack` leaves meets
every per-slot clause at its slot against the record's last log with the
crossing decision appended, read under the `Agreed` value `a'` the SYN,ACK
completes (RFC 7323 sections 2.2 and 3.2).

* `crossing_spec_facts`: the incoming packet is a SYN,ACK without RST.
* `finalRow_of`: the native final row as `finalRow`, with its `RowFacts`.
* `synRecvCrossing_procRowOk`: `ProcRowOk` of the final row, from the arm's
  premises, the value `a'` (named input: its fields and `Same inc.agreed a'
  inc.proto`),
  that the SYN,ACK counts as the crossing one (`crossingSynAck`), and three
  named facts (`hece`, `hfresh`, `hmay`, see the theorem).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvCrossingRowFields
open TcpLayerTopHandshakeSynRecvCrossingRowLog (CrossingLogFacts)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome crossingMarked)
open TcpLayerTopHandshakeSynRecvClassifyEnv (SynRecvEnv)
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision crossingDecision_tsVal)
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopHandshakeSynRecvFront (SynRecvFront arrOf)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCrossingRowStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A crossing SYN,ACK (RFC 7323 section 3.2) is a SYN,ACK without RST. -/
theorem crossing_spec_facts {p : List Event} {x : Rx} (hc : crossingSynAck p x = true) :
    x.seg.isSynAck = true ∧ x.seg.header.flags.rst = false := by
  have ht := crossingSynAckTests_of hc
  unfold crossingSynAckTests at ht
  split at ht
  · simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true'] at ht
    exact ⟨ht.1, ht.2.1⟩
  · cases ht

/-- SYN-RECEIVED is not synchronized: no ACK of our SYN processed. -/
theorem established_false_of_sr {a : Agreed} {p : List Event} (h : phase a p = .synReceived) :
    established a p = false := by
  unfold phase at h
  cases he : established a p
  · rfl
  · rw [he] at h
    simp at h

section native

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The row `crossing_syn_ack` leaves on the marked row, as `finalRow`. The
ECN-Echo bit is the row's (`hece`: the marked branches return before the CE
mark is taken). -/
theorem finalRow_of (lw : PoolProofs.Lawful iR iM) {row c1 c' : conn.Conn B E} {eff : U64}
    {sg : arrive.Seg} {arv : Arrival} {reply : arrive.Reply} {bytes : Bytes}
    {queued : List UInt32}
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg arv reply)
    (hece : c1.ecn.ece_owed = row.ecn.ece_owed)
    (hfin : arrive.Conn.crossing_syn_ack iR iM eR eM c1 sg = ok c')
    (hseg : SegRel sg arv.segment)
    (hnow : row.now.val ≤ eff.val) (heff_far : eff.val < seq.FAR.val)
    (hsr : row.state = .SynReceived)
    (huna : row.send.una = row.send.iss) (hsa : arv.segment.isSynAck = true) :
    ∃ k : Took, c' = finalRow row eff k ∧
      RowFacts lw row (crossingDecision { row with now := eff } eff.val bytes arv queued) eff k ∧
      ColdMaskSound c' ∧ k.ch.count.val ≤ row.settings.challenge_limit.val ∧ k.ch = c1.challenge := by
  have hch := crossing.row.challenge_le
  have hinv_at := crossing.inv_at
  have deferred : c'.cold_mask.val &&& conn.COLD_DEFERRED.val = row.cold_mask.val &&& conn.COLD_DEFERRED.val :=
    (TcpLayerTopHandshakeSynRecvCrossingArm.crossing_final_frame crossing.row hfin).2.2.2.2.2.2.2.1
  obtain ⟨ak, ow, ch, ece, cm, invAt, rfl⟩ : ∃ ak ow ch ece cm invAt,
      c1 = TcpLayerTopDataGeneralClassify.owing (crossingMarked { row with now := eff }) ak ow ch ece cm invAt :=
    ⟨_, _, _, _, _, _, crossing.row.eq⟩
  obtain ⟨how, hak⟩ := crossing.owed
  have how' : ow = true := how
  have hak' : ak = true := hak
  have hece' : ece = row.ecn.ece_owed := hece
  subst how' hak' hece'
  obtain ⟨e, eoff, ekeep, wkeep, elim, sound⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingRowNative.crossing_syn_ack_take iR iM eR eM lw _ c' _ rfl hfin
  have hiff := ecnTurnsOff_iff hseg.flags hsa
  obtain ⟨ack, -, hlt, hle⟩ := crossing.covers
  have hlt' : row.send.iss.val < ack.val := hlt
  have hle' : ack.val ≤ row.send.max.val := hle
  let k : Took := ⟨ch, c'.incarnation.cold_mask, row.incarnation.ts_recent,
    row.incarnation.agreed.send_mss, c'.incarnation.agreed.send_shift,
    c'.incarnation.agreed.receive_shift, row.incarnation.agreed.stamps, c'.incarnation.agreed.scaling,
    row.incarnation.congestion.mss, row.incarnation.congestion.cwnd,
    row.incarnation.karn.active, row.incarnation.recv_cold.ts_recent_at,
    c'.incarnation.agreed.ecn, c'.incarnation.ecn.ece_owed, invAt⟩
  refine ⟨k, e, ?_, sound, hch, rfl⟩
  refine ⟨hsr, show row.send.iss.val < row.send.max.val by omega, huna, hnow, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ?_, fun hn => eoff (hiff.mpr hn),
    fun hn => ekeep (fun ht => absurd (hiff.mp ht) (by rw [show arv.segment.isNonEcnSetup = false from hn]; simp)),
    rfl, elim.trans crossing.row.limited, deferred, hinv_at, rfl, heff_far,
    ⟨crossing.checks.1, crossing.checks.2, crossing.rst⟩⟩
  obtain ⟨h1, h2, h3⟩ := wkeep
  exact ⟨h1, h2, h3⟩

end native

variable {M Bf Rn Rw Ow : Type}

/-- `ProcRowOk` of the final row of the SYN-RECEIVED marked crossing arm (the
second conjunct of `SynRecvCrossingStepOk`), against the record's last log
with the crossing decision appended, read under `a'`.

Inputs beyond the arm's premises:
* `a'`: its fields (SendMSS of the old value, the final row's shifts and
  Timestamps, PAWS on) and `Same inc.agreed a' inc.proto`;
* `hcross`: the SYN,ACK counts as the crossing one;
* `hece` (native): the marked run keeps the ECN-Echo bit (both marking
  branches of `arrive_open_general_with` return before the CE mark);
* `hfresh`: the row reads of an awaited row whose SYN offered Timestamps
  that the crossed SYNs left off (Last.ACK.sent = RCV.NXT = IRS + 1, no data
  sent, the timestamp byte count unset, no timestamp state on the log, our
  SYNs carry the TSopt), read where Timestamps turn on;
* `hmay`: the SYN,ACK does not make ECN marking allowed where it was not;
* `hquiet`: the awaited row owes no ECN-Echo and its log has sent no ECT
  (read where a non-ECN-setup SYN,ACK turns ECN off). -/
theorem synRecvCrossing_procRowOk {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn} {a' : Agreed}
    (F : SynRecvFront mem laws config key cookieKey deviceMtu s l now srcA dstA net bytes syns traffic segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hnoCong : ∀ j, congestionNow ((entries inc.log).take j) = none)
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c')
    -- `a'`
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = c'.agreed.receive_shift.val)
    (ha_s : a'.sndShift = c'.agreed.send_shift.val)
    (ha_ts : a'.tsOk = (match c'.agreed.stamps with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true)
    (hsame : TcpLayerTopAgreedSameBase.Same inc.agreed a' inc.proto)
    -- the crossing SYN,ACK
    (hcross : crossingSynAck inc.proto
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued) = true)
    (hpass : passiveOpen inc.proto = false)
    -- named facts
    (hece : c1.ecn.ece_owed = row.ecn.ece_owed)
    (hmay : ecnMayMark (inc.proto ++ [.received
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued)]) = true → ecnMayMark inc.proto = true)
    (hquiet : row.ecn.ece_owed = false ∧ ectEver inc.proto = false) :
    ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu
      { ({ s2 with rows := back2 (some (TcpEffect.waitedRow c')) } : Tcp M Bf Rn Rw Ow) with
        reports_owed := c'.reports.pending || s2.reports_owed }
      (l ++ [procEv (slotRecordId at_ row) inc.pair
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip])
      at_ c'
      (crossingInc inc a'
        (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          rs.queued) segIn.ip) := by
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hsa, -⟩ := crossing_spec_facts hcross
  have heff_far : eff.val < seq.FAR.val := by
    have h1 := TcpLayerStepClock.callTime_lt_far now
    have h2 := hRel.clock_inv.clock_lt_far
    rw [F.eff_eq]; omega
  obtain ⟨k, rfl, RF, hcold, hch, -⟩ := finalRow_of (bufLaw laws) (bytes := segIn.bytes) (queued := rs.queued)
    crossing hece hfin hseg hle heff_far hsr env.una_iss hsa
  have hest := established_false_of_sr env.phase
  have hiu : row.send.iss.val ≤ row.send.una.val := by rw [env.una_iss]
  have hss := hm.snd_sync hft RF.sent
  have L : CrossingLogFacts inc a'
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued) rs :=
    { act := rfl, same := hsame, cross := hcross, synAck := hsa, rcv := env.rcv,
      queued := rfl, rcvNxt := env.rcv_next.symm,
      peer := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase,
      flt := fun _ => by
        have h1 : row.send.iss.val ≤ row.send.una.val := env.send_iss_una
        have h2 : row.send.una.val ≤ row.send.next.val := env.send_una_nxt
        have h3 : row.send.next.val ≤ row.send.max.val := env.send_nxt_max
        have h4 : row.send.max.val - row.send.una.val ≤ 1073741826 := env.send_span
        rw [hss.2.1, hss.2.2.1, UInt32.toNat_sub]
        simp only [TcpLayerArrive.ofNat32, Nat.reducePow]
        omega }
  have hmatch' := finalRow_rowMatchesInc (hnoCong := hnoCong) (l := l) (nm := slotRecordId at_ row) (m := segIn.ip) L hm RF
    ha_mss ha_r ha_s ha_ts ha_paws hest hpass rfl env.ts_now env.ts_some env.ts_sync rfl
    env.recv_win env.send_span rfl hmay hquiet
  exact TcpLayerTopHandshakeSynRecvCrossingRow.finalRow_procRowOk hRows hNB hDue
    (hRel.clock_inv.row_ecn_hold_clock at_ row hslot) hslot hcs_nm hm RF hcold hch
    (by show s.clock.val ≤ s2.clock.val; rw [F.clock2, F.eff_eq]; omega) hpass hmatch'

#print axioms synRecvCrossing_procRowOk

end TcpLayerTopHandshakeSynRecvCrossingRowStep
