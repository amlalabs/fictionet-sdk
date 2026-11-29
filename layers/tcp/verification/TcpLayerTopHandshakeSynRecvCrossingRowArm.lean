import TcpLayerTopHandshakeSynRecvCrossingRowEce
import TcpLayerTopRowReads
import TcpLayerTopHandshakeSynSentAgreedEventCommon
import TcpLayerTopDataGeneralRx
import TcpLayerTopCloseArriveOpenFinRfc
import TcpLayerTopDataArriveRfcCore

/-! # The SYN-RECEIVED crossing SYN,ACK: `ProcRowOk` from the arm's facts

`synRecvCrossing_procRowOk_of_arm`: the ProcRowOk conjunct of
`SynRecvCrossingStepOk` with two more of the named inputs of
`TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run`
gone:

* the "may mark" test (`ecnMayMark_snoc_crossing`). RFC 3168 section 6.1.1:
  "If a host has received at least one non-ECN-setup SYN or non-ECN-setup
  SYN-ACK packet, then it SHOULD NOT set ECT on data packets." The crossing
  SYN,ACK follows the peer's initial SYN on the log, so after it marking is
  allowed only if that SYN was ECN-setup, and then it was allowed before.
* the decoded Window Scale option: read from the decoder's option summary
  (`TcpSegmentRfc.Rep`, which the dispatcher holds for its segment as
  `takeSeg_spec`).

The awaited-row reads where Timestamps turn on are the row read
`TcpLayerTopRowReads.AwaitedFresh` (`RowReads.awaited_fresh`); its producer at
the SYN-SENT crossing step is `awaitedFresh_of_crossing`. Where a
non-ECN-setup SYN,ACK turns ECN off, the awaited row owes no ECN-Echo and its
log sent no ECT: the row read `TcpLayerTopRowReads.AwaitedQuiet`
(`RowReads.awaited_quiet`), produced at the SYN-SENT crossing step by
`awaitedQuiet_of_crossing`.
-/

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

namespace TcpLayerTopHandshakeSynRecvCrossingRowArm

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
    unfold ecnMayMark at h ⊢
    rw [hps, TcpLayerTopHandshakePreEstRxTrace.txs_snoc_rx, List.any_append, List.any_append] at h
    obtain ⟨hA, hC, hN⟩ := bool_may _ _ _ _ _ _ h
    have hE : (peerSyns p).any (·.isEcnSetup) = true := by
      apply List.any_eq_true.mpr
      refine ⟨theirs.seg, hmem, ?_⟩
      have hn : theirs.seg.isNonEcnSetup = false := by
        cases hv : theirs.seg.isNonEcnSetup
        · rfl
        · have := List.any_eq_true.mpr ⟨theirs.seg, hmem, hv⟩
          rw [hN] at this
          cases this
      unfold Segment.isNonEcnSetup at hn
      rw [hsyn] at hn
      cases hv : theirs.seg.isEcnSetup
      · rw [hv] at hn; cases hn
      · rfl
    rw [hA, hE, hC, hN]
    rfl

#print axioms ecnMayMark_snoc_crossing

/-! ## The awaited-row reads where Timestamps turn on -/

/-- The clause (`TcpLayerTopRowReads.AwaitedFresh`, carried in `RowReads`) read
where the crossing SYN,ACK arrives. -/
theorem awaitedFresh_fresh {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : TcpLayerTopRowReads.AwaitedFresh row inc) (hsr : row.state = .SynReceived) (hpass : passiveOpen inc.proto = false)
    (haw : row.incarnation.send_cold.crossing = .Awaited) :
    row.agreed.stamps = .Off → TcpLayerUser.connSynTimestampOffer row = true →
      row.last_ack_sent = row.recv.next ∧ row.recv.next.val = row.recv.irs.val + 1 ∧
      (∀ t, bytesSent inc.proto t = 0) ∧ row.send_cold.ts_bytes.val < 2147483648 ∧
      row.send_cold.ts_bytes_at.val ≤ row.now.val ∧ tsState inc.agreed inc.proto = none ∧
      (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true := by
  exact h hsr hpass haw

#print axioms awaitedFresh_fresh

/-- **`AwaitedFresh` at the SYN-SENT crossing step** (RFC 9293 section
3.10.7.3, fourth check: a bare SYN in SYN-SENT moves the row to SYN-RECEIVED
with RCV.NXT = IRS + 1 and Last.ACK.sent = RCV.NXT, the SYN's text not taken).
The SYN-SENT row's `SynSentFresh` gives no data sent and the timestamp byte
count; the log before is unprocessed, so the timestamp state after the
crossing SYN is the one it starts (`tsInitFrom`), none when the SYN carries no
TSval (`htsv`: Timestamps left off with our offer on, RFC 7323 section 3.2);
our SYNs' TSopt is the pinned offer (`hours`). -/
theorem awaitedFresh_of_crossing {Bf Rn : Type} {row after : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx}
    (fresh : TcpLayerTopRowReads.SynSentFresh row inc)
    (hnp : TcpLayerTopHandshakeSynSentAgreedBase.NoProc inc.proto)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hlas : after.last_ack_sent = after.recv.next)
    (hnx : after.recv.next.val = after.recv.irs.val + 1)
    (hts : after.send_cold.ts_bytes = row.send_cold.ts_bytes)
    (hat : after.send_cold.ts_bytes_at = row.send_cold.ts_bytes_at)
    (hnow : row.now.val ≤ after.now.val)
    (htsv : after.agreed.stamps = .Off → TcpLayerUser.connSynTimestampOffer after = true →
      x.d.tsVal = none)
    (hours : TcpLayerUser.connSynTimestampOffer after = true →
      (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true) :
    TcpLayerTopRowReads.AwaitedFresh after inc' := by
  intro _ _ _ hoff hoffer
  have hbytes : ∀ t, bytesSent inc'.proto t = 0 := fun t => by
    rw [hproto, TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
    exact fresh.bytes_zero t
  have hsmall : after.send_cold.ts_bytes.val < 2147483648 := by
    rw [hts]; exact fresh.ts_bytes_small
  have hle : after.send_cold.ts_bytes_at.val ≤ after.now.val := by
    rw [hat]; have := fresh.ts_bytes_at_le; omega
  have hnone : tsState inc'.agreed inc'.proto = none := by
    rw [hproto, TcpLayerTopDataGeneralRx.tsState_snoc_received,
      TcpLayerTopHandshakeSynSentAgreedEventCommon.tsState_none _ _ hnp]
    unfold rxEffect
    simp [TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp, hsyn, hact, tsInitFrom,
      htsv hoff hoffer]
  have hsyns : (ourSyns inc'.proto).any (fun s => !s.tsValues.isEmpty) = true := by
    rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ourSyns_snoc_received]
    exact hours hoffer
  exact ⟨hlas, hnx, hbytes, hsmall, hle, hnone, hsyns⟩

#print axioms awaitedFresh_of_crossing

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
    (matched : RowMatchesInc lwB lwE log nm row inc) (state : row.state = .SynSent)
    (fresh : TcpLayerTopRowReads.SynSentFresh row inc)
    (hproto : inc'.proto = inc.proto ++ [.received x])
    (ece : after.ecn.ece_owed = row.ecn.ece_owed) :
    TcpLayerTopRowReads.AwaitedQuiet after inc' := by
  intro _ _ _
  have hft : HasFourTuple row.state := by rw [state]; trivial
  have hect : ectEver inc.proto = false := by
    cases h : ectEver inc.proto
    · rfl
    · have hon := (matched.ecn_sync hft).1 h
      rw [fresh.ecn_off] at hon
      cases hon
  refine ⟨by rw [ece]; exact fresh.ece_clear, ?_⟩
  rw [hproto, TcpLayerTopCloseArriveOpenFinRfc.ectEver_snoc_received]
  exact hect

#print axioms awaitedQuiet_of_crossing

/-- `hours` of `awaitedFresh_of_crossing` from the SYN-SENT row's match
(`RowMatchesInc.syn_sent_syns`: every SYN of ours carries a TSopt exactly when
the row's offer is on) and a SYN of ours on the log, with the offer kept by
the crossing SYN. -/
theorem crossing_ours_of_synSent {Bf Rn : Type} {row after : conn.Conn Bf Rn} {p : List Event}
    (hsyns : ∀ s ∈ ourSyns p, (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row)
    (hsent : ourSyns p ≠ [])
    (hoffer : TcpLayerUser.connSynTimestampOffer after = TcpLayerUser.connSynTimestampOffer row) :
    TcpLayerUser.connSynTimestampOffer after = true →
      (ourSyns p).any (fun s => !s.tsValues.isEmpty) = true := by
  intro hon
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hsent
  exact List.any_eq_true.mpr ⟨s, hs, by rw [hsyns s hs, ← hoffer, hon]⟩

#print axioms crossing_ours_of_synSent

/-! ## `ProcRowOk` of the arm's final row -/

/-- `TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run`
with the "may mark" test proved (`ecnMayMark_snoc_crossing`), the Window Scale
option read from the decoder's option summary `hrep`, and the awaited-row
reads taken from `RowReads.awaited_fresh` and `RowReads.awaited_quiet` of the
row against its last log. -/
theorem synRecvCrossing_procRowOk_of_arm {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    {a' : Agreed}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (hrep : TcpSegmentRfc.Rep decoded.options seg.options)
    (hgen : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c1))
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg decoded.options.window_scale = ok c')
    (ha_mss : a'.sendMss = inc.agreed.sendMss) (ha_r : a'.rcvShift = c'.agreed.receive_shift.val)
    (ha_s : a'.sndShift = c'.agreed.send_shift.val)
    (ha_ts : a'.tsOk = (match c'.agreed.stamps with | .On => true | .Off => false))
    (ha_paws : a'.pawsEnabled = true)
    (hsame : TcpLayerTopAgreedSameBase.Same inc.agreed a' inc.proto)
    (hcross : crossingSynAck inc.proto
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued) = true)
    (hpass : passiveOpen inc.proto = false)
    (hfresh : TcpLayerTopRowReads.AwaitedFresh row inc)
    (hquiet : TcpLayerTopRowReads.AwaitedQuiet row inc) :
    ProcRowOk mem laws config key
      { ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with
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
  have hws : decoded.options.window_scale.map (·.val) = seg.wsValues.head? := hrep.ws
  have hact : (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
      rs.queued).d.action = .replyAck := rfl
  exact TcpLayerTopHandshakeSynRecvCrossingRowEce.synRecvCrossing_procRowOk_of_run F hRel hRows hNB hDue
    hslot hsr hcs_nm hm env hseg hgen crossing hfin ha_mss ha_r ha_s ha_ts ha_paws hsame hcross hws hpass
    (awaitedFresh_fresh hfresh hsr hpass haw)
    (ecnMayMark_snoc_crossing _ _ (by rw [hact]; decide) hcross hsa)
    (hquiet hsr hpass haw)

#print axioms synRecvCrossing_procRowOk_of_arm

end TcpLayerTopHandshakeSynRecvCrossingRowArm
