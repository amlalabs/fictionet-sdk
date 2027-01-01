import TcpLayer.Lemmas.Data.EcnRefused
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
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.SendBounds
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Ece
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Log
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Row.Step
import TcpLayer.Lemmas.Handshake.SynRecv.Front
import TcpLayer.Lemmas.Handshake.SynSent.Crossing.Step
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentCrossingStep (crossingInc)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopHandshakeSynRecvClassify (CrossingTimestampOutcome)
open TcpLayerTopHandshakeSynRecvClassifyEnv (SynRecvEnv)
open TcpLayerTopHandshakeSynRecvCrossingArm (crossingDecision)
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopHandshakeSynRecvFront (SynRecvFront arrOf)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvCrossingRowArm

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # The SYN-RECEIVED crossing SYN,ACK: `ProcRowOk` from the arm's facts

`synRecvCrossing_procRowOk_of_arm`: the ProcRowOk conjunct of
`SynRecvCrossingStepOk` with one more of the named inputs of
`TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run`
gone:

* the "may mark" test (`ecnMayMark_snoc_crossing`). RFC 3168 section 6.1.1:
  "If a host has received at least one non-ECN-setup SYN or non-ECN-setup
  SYN-ACK packet, then it SHOULD NOT set ECT on data packets." The crossing
  SYN,ACK follows the peer's initial SYN on the log, so after it marking is
  allowed only if that SYN was ECN-setup, and then it was allowed before.

The awaited-row reads where Timestamps turn on are the row read
`TcpLayerTopRowReads.AwaitedFresh` (`RowReads.awaited_fresh`); its producer at
the SYN-SENT crossing step is `awaitedFresh_of_crossing`. Where a
non-ECN-setup SYN,ACK turns ECN off, the awaited row owes no ECN-Echo and its
log sent no ECT: the row read `TcpLayerTopRowReads.AwaitedQuiet`
(`RowReads.awaited_quiet`), produced at the SYN-SENT crossing step by
`awaitedQuiet_of_crossing`.
-/

/-! ## The "may mark" test -/

private theorem bool_may (a b c d e f : Bool) (h : (a && (b || f) && !c && !(d || e)) = true) :
    a = true ∧ c = false ∧ d = false := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- RFC 3168 section 6.1.1: the crossing SYN,ACK does not make ECN marking
allowed where it was not. It comes after the peer's initial SYN on the log,
so "may mark" after it needs that SYN to be ECN-setup (no non-ECN-setup SYN
received), and the SYN alone already allowed marking. -/
theorem ecnMayMark_snoc_crossing (p : List Event) (x : Rx) (hne : x.d.action ≠ .process)
    (hc : crossingSynAck p x = true) (hsa : x.seg.isSynAck = true)
    (h : ecnMayMark (p ++ [.received x]) = true) : ecnMayMark p = true := by
  have hps := TcpLayerTopHandshakeSynRecvCrossingRowLog.peerSyns_snoc_crossing p x hne hc hsa
  have ht := crossingSynAckTests_of hc
  unfold crossingSynAckTests at ht
  cases hf2 : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
  | none =>
    rw [hf2] at ht
    cases hf1 : (txs p).find? (·.seg.isInitialSyn) <;> simp [hf1] at ht
  | some theirs =>
    have hmem : theirs.seg ∈ peerSyns p := by
      simp [peerSyns, hf2]
    have hsyn : theirs.seg.isSyn = true := by
      have hp := List.find?_some hf2
      simp only [Bool.and_eq_true, Segment.isInitialSyn] at hp
      exact hp.1.1
    have ack : x.seg.header.flags.ack = true := (Bool.and_eq_true_iff.mp hsa).2
    unfold ecnMayMark at h ⊢
    rw [TcpLayerEcnRefused.ecnRefused_snoc_peerSyn hps (TcpLayerEcnRefused.refusesEcn_of_ack ack),
      hps, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx, List.any_append] at h
    obtain ⟨hA, hC, hN⟩ := bool_may _ _ _ _ _ _ h
    have hE : (peerSyns p).any (·.isEcnSetup) = true := by
      apply List.any_eq_true.mpr
      refine ⟨theirs.seg, hmem, ?_⟩
      have hn : theirs.seg.isNonEcnSetup = false := by
        cases hv : theirs.seg.isNonEcnSetup
        · rfl
        · have := List.any_eq_true.mpr ⟨theirs.seg, hmem, hv⟩
          rw [TcpLayerEcnRefused.peerSyns_of_not_refused hN] at this
          cases this
      unfold Segment.isNonEcnSetup at hn
      rw [hsyn] at hn
      cases hv : theirs.seg.isEcnSetup
      · rw [hv] at hn; cases hn
      · rfl
    rw [hA, hE, hC, hN]
    rfl

#print axioms ecnMayMark_snoc_crossing

/-- **`AwaitedQuiet` at the SYN-SENT crossing step** (RFC 9293 section
3.10.7.3, fourth check). The SYN-SENT row owes no ECN-Echo and has ECN off
(`SynSentFresh`), so its log sent no ECT (`ecn_sync`: ECT only with ECN on,
RFC 3168 section 6.1.2); the crossing SYN keeps the owed ECN-Echo (`ece`) and
adds no sent segment. -/
theorem awaitedQuiet_of_crossing {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {log : List (CallsEv Msg)} {nm : Nat} {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (matched : RowMatchesInc deviceMtu lwB lwE log nm row inc) (state : row.state = .SynSent)
    (fresh : TcpLayerTopRowReads.SynSentFresh row inc)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (ece : after.ecn.ece_owed = row.ecn.ece_owed) :
    TcpLayerTopRowReads.AwaitedQuiet after inc' := by
  intro _
  have hft : HasFourTuple row.state := by rw [state]; trivial
  have hect : ectEver inc.proto = false := by
    cases h : ectEver inc.proto
    · rfl
    · have hon := (matched.ecn_sync hft).1 h
      rw [fresh.ecn_off] at hon
      cases hon
  refine ⟨?_, fun _ _ => ece.trans fresh.ece_clear⟩
  rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
  exact hect

#print axioms awaitedQuiet_of_crossing

/-! ## `ProcRowOk` of the arm's final row -/

variable {M Bf Rn Rw Ow : Type}

/-- `TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run`
with the "may mark" test proved (`ecnMayMark_snoc_crossing`) and the awaited-row
reads taken from `RowReads.awaited_fresh` and `RowReads.awaited_quiet` of the
row against its last log. -/
theorem synRecvCrossing_procRowOk_of_arm {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    {a' : Agreed}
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
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1))
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg = ok c')
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = c'.agreed.receive_shift.val)
    (ha_s : a'.sndShift = c'.agreed.send_shift.val)
    (ha_ts : a'.tsOk = (match c'.agreed.stamps with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true)
    (hsame : TcpLayerTopAgreedSameBase.Same inc.agreed a' inc.proto)
    (hcross : crossingSynAck inc.proto
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued) = true)
    (hpass : passiveOpen inc.proto = false)
    (hquiet : TcpLayerTopRowReads.AwaitedQuiet row inc) :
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
  have hsa := (TcpLayerTopHandshakeSynRecvCrossingRowStep.crossing_spec_facts hcross).1
  have haw : row.incarnation.send_cold.crossing = .Awaited := crossing.awaited
  have hact : (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      rs.queued).d.action = .replyAck := rfl
  exact TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run (hnoCong := hnoCong) F hRel hRows hNB hDue
    hslot hsr hcs_nm hm env hseg hgen crossing hfin ha_mss ha_r ha_s ha_ts ha_paws hsame hcross hpass
    (ecnMayMark_snoc_crossing _ _ (by rw [hact]; decide) hcross hsa)
    ⟨(hquiet hsr).2 hpass haw, (hquiet hsr).1⟩

#print axioms synRecvCrossing_procRowOk_of_arm

end TcpLayerTopHandshakeSynRecvCrossingRowArm
