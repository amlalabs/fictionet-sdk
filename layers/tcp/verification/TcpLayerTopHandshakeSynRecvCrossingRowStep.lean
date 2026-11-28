import TcpLayerTopHandshakeSynRecvCrossingRow

/-! # The SYN-RECEIVED crossing SYN,ACK: `ProcRowOk` of the arm's final row

The second conjunct of `TcpLayerTopHandshakeSynRecvCrossingArm.SynRecvCrossingStepOk`:
on the marked run (the arm's premises), the row `crossing_syn_ack` leaves meets
every per-slot clause at its slot against the record's last log with the
crossing decision appended, read under the `Agreed` value `a'` the SYN,ACK
completes (RFC 7323 sections 2.2 and 3.2).

* `crossing_spec_facts`: what `crossingSynAck` says of the SYN,ACK and the log:
  a SYN,ACK, no RST, our initial SYN sent (so the log is no passive open).
* `finalRow_of`: the native final row as `finalRow`, with its `RowFacts`.
* `synRecvCrossing_procRowOk`: `ProcRowOk` of the final row, from the arm's
  premises, the value `a'` (named input: its fields and `Same inc.agreed a'
  inc.proto`, the statement of CLAUDE-tcp-crossing-step-log's construction),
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
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCrossingRowStep

/-- A crossing SYN,ACK (RFC 7323 section 3.2): a SYN,ACK without RST, after our
initial SYN, so the log is not a passive open. -/
theorem crossing_spec_facts {p : List Event} {x : Rx} (hc : crossingSynAck p x = true) :
    x.seg.isSynAck = true ∧ x.seg.header.flags.rst = false ∧ passiveOpen p = false := by
  have ht := crossingSynAckTests_of hc
  unfold crossingSynAckTests at ht
  split at ht
  · rename_i ours theirs hours _
    simp only [Bool.and_eq_true, and_assoc, Bool.not_eq_true'] at ht
    obtain ⟨hsa, hrst, -⟩ := ht
    refine ⟨hsa, hrst, ?_⟩
    have hmem : ours ∈ txs p := List.mem_of_find?_eq_some hours
    have hinit := List.find?_some hours
    unfold passiveOpen ourSyns
    have hany : (((txs p).map (·.seg)).filter (·.isSyn)).any (·.isInitialSyn) = true := by
      rw [List.any_eq_true]
      refine ⟨ours.seg, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ours, hmem, rfl⟩, ?_⟩, hinit⟩
      simp only [Segment.isInitialSyn, Bool.and_eq_true] at hinit
      exact hinit.1
    rw [hany]
    rfl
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
variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The row `crossing_syn_ack` leaves on the marked row, as `finalRow`. The
ECN-Echo bit is the row's (`hece`: the marked branches return before the CE
mark is taken). -/
theorem finalRow_of (lw : PoolProofs.Lawful iR iM) {row c1 c' : conn.Conn B E} {eff : U64}
    {sg : arrive.Seg} {arv : Arrival} {reply : arrive.Reply} {ws : Option U8} {bytes : Bytes}
    {queued : List UInt32}
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg arv reply)
    (hece : c1.ecn.ece_owed = row.ecn.ece_owed)
    (hfin : arrive.Conn.crossing_syn_ack iR iM eR eM c1 sg ws = ok c')
    (hseg : SegRel sg arv.segment)
    (hws : ws.map (·.val) = arv.segment.wsValues.head?)
    (hnow : row.now.val ≤ eff.val) (hsr : row.state = .SynReceived)
    (huna : row.send.una = row.send.iss) (hsa : arv.segment.isSynAck = true) :
    ∃ k : Took, c' = finalRow row eff k ∧
      RowFacts lw row (crossingDecision { row with now := eff } eff.val bytes arv queued) eff k ∧
      ColdMaskSound c' ∧ k.ch.count.val ≤ row.settings.challenge_limit.val := by
  have hch := crossing.row.challenge_le
  obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
      c1 = TcpLayerTopDataGeneralClassify.owing (crossingMarked { row with now := eff }) ak ow ch ece cm :=
    ⟨_, _, _, _, _, crossing.row.eq⟩
  obtain ⟨how, hak⟩ := crossing.owed
  have how' : ow = true := how
  have hak' : ak = true := hak
  have hece' : ece = row.ecn.ece_owed := hece
  subst how' hak' hece'
  obtain ⟨e, eoff, ekeep, ton, toff, won, woff, sound⟩ :=
    TcpLayerTopHandshakeSynRecvCrossingRowNative.crossing_syn_ack_take iR iM eR eM lw _ c' _ _ rfl hfin
  have hiff := ecnTurnsOff_iff hseg.flags hsa
  obtain ⟨ack, -, hlt, hle⟩ := crossing.covers
  have hlt' : row.send.iss.val < ack.val := hlt
  have hle' : ack.val ≤ row.send.max.val := hle
  let k : Took := ⟨ch, c'.incarnation.cold_mask, c'.incarnation.ts_recent,
    c'.incarnation.agreed.send_mss, c'.incarnation.agreed.send_shift,
    c'.incarnation.agreed.receive_shift, c'.incarnation.agreed.stamps, c'.incarnation.agreed.scaling,
    c'.incarnation.congestion.mss, c'.incarnation.karn.active, c'.incarnation.recv_cold.ts_recent_at,
    c'.incarnation.agreed.ecn, c'.incarnation.ecn.ece_owed⟩
  have hts_iff : sg.stamps.isSome = !arv.segment.tsValues.isEmpty := by
    have h := hseg.stamps
    cases hs : sg.stamps with
    | none =>
      rw [hs] at h
      cases hv : arv.segment.tsValues with
      | nil => rfl
      | cons _ _ => rw [hv] at h; cases h
    | some p =>
      rw [hs] at h
      cases hv : arv.segment.tsValues with
      | nil => rw [hv] at h; cases h
      | cons _ _ => rfl
  have hws_iff : ws.isSome = !arv.segment.wsValues.isEmpty := by
    cases hw : ws with
    | none =>
      rw [hw] at hws
      cases hv : arv.segment.wsValues with
      | nil => rfl
      | cons _ _ => rw [hv] at hws; cases hws
    | some p =>
      rw [hw] at hws
      cases hv : arv.segment.wsValues with
      | nil => rw [hv] at hws; cases hws
      | cons _ _ => rfl
  have htsT : ∀ x : Rx, x.seg = arv.segment →
      (TsOn row x ↔ TcpLayerTopHandshakeSynRecvCrossingRowNative.TsTurns
        (TcpLayerTopDataGeneralClassify.owing (crossingMarked { row with now := eff }) true true ch
          row.ecn.ece_owed cm) sg.stamps) := by
    intro x hx
    unfold TsOn TcpLayerTopHandshakeSynRecvCrossingRowNative.TsTurns
    rw [hx, hts_iff]
    exact Iff.rfl
  have hwsT : ∀ x : Rx, x.seg = arv.segment →
      (WsOn row x ↔ TcpLayerTopHandshakeSynRecvCrossingRowNative.WsTurns
        (TcpLayerTopDataGeneralClassify.owing (crossingMarked { row with now := eff }) true true ch
          row.ecn.ece_owed cm) ws) := by
    intro x hx
    unfold WsOn TcpLayerTopHandshakeSynRecvCrossingRowNative.WsTurns
    rw [hx, hws_iff]
    exact Iff.rfl
  refine ⟨k, e, ?_, sound, hch⟩
  refine ⟨hsr, show row.send.iss.val < row.send.max.val by omega, huna, hnow, fun hT => ?_, fun hT => ?_,
    fun hW => ?_, fun hW => ?_, fun hn => eoff (hiff.mpr hn),
    fun hn => ekeep (fun ht => absurd (hiff.mp ht) (by rw [show arv.segment.isNonEcnSetup = false from hn]; simp))⟩
  · obtain ⟨v, ev, hsv, h1, h2, h3, h4, h5, h6⟩ := ton ((htsT _ rfl).mp hT)
    refine ⟨h1, h3, h4, h5, h6, ?_⟩
    show _ = some (UInt32.ofNat c'.incarnation.ts_recent.val)
    simp [crossingDecision_tsVal _ _ _ _ _ hseg, hsv, h2]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := toff (fun h => hT ((htsT _ rfl).mpr h))
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨sh, -, h1, h2, h3, h4⟩ := won ((hwsT _ rfl).mp hW)
    refine ⟨h1, ?_, h3, h4⟩
    show c'.incarnation.agreed.send_shift.val ≤ 14
    rw [h2]
    split
    · simp
    · rename_i hgt
      have h14 : (14#u8 : U8).val = 14 := by decide
      have hlt : ¬ ((14#u8 : U8).val < sh.val) := hgt
      omega
  · obtain ⟨h1, h2, h3⟩ := woff (fun h => hW ((hwsT _ rfl).mpr h))
    exact ⟨h1, h2, h3⟩

end native

/-- `ProcRowOk` of the final row of the SYN-RECEIVED marked crossing arm (the
second conjunct of `SynRecvCrossingStepOk`), against the record's last log
with the crossing decision appended, read under `a'`.

Inputs beyond the arm's premises:
* `a'`: its fields (SendMSS of the old value, the final row's shifts and
  Timestamps, PAWS on) and `Same inc.agreed a' inc.proto`;
* `hcross`: the SYN,ACK counts as the crossing one;
* `hws`: the decoded Window Scale option is the segment's first one;
* `hece` (native): the marked run keeps the ECN-Echo bit (both marking
  branches of `arrive_open_general_with` return before the CE mark);
* `hfresh`: the row reads of an awaited row whose SYN offered Timestamps
  that the crossed SYNs left off (Last.ACK.sent = RCV.NXT = IRS + 1, no data
  sent, the timestamp byte count unset, no timestamp state on the log, our
  SYNs carry the TSopt), read where Timestamps turn on;
* `hmay`: the SYN,ACK does not make ECN marking allowed where it was not;
* `hquiet`: the awaited row owes no ECN-Echo and its log has sent no ECT
  (read where a non-ECN-setup SYN,ACK turns ECN off). -/
theorem synRecvCrossing_procRowOk {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c1 c' : conn.Conn Bf Rn} {a' : Agreed}
    (F : SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends)
    (hRel : TcpTopRel mem laws config key s l h)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hsr : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (env : SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs)
    (hseg : SegRel sg seg)
    (crossing : CrossingTimestampOutcome { row with now := eff } c1 sg (arrOf srcA dstA segIn seg).arrival reply)
    (hfin : arrive.Conn.crossing_syn_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 sg decoded.options.window_scale = ok c')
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
    (hws : decoded.options.window_scale.map (·.val) = seg.wsValues.head?)
    -- named facts
    (hece : c1.ecn.ece_owed = row.ecn.ece_owed)
    (hfresh : row.agreed.stamps = .Off → TcpLayerUser.connSynTimestampOffer row = true →
      row.last_ack_sent = row.recv.next ∧ row.recv.next.val = row.recv.irs.val + 1 ∧
      (∀ t, bytesSent inc.proto t = 0) ∧ row.send_cold.ts_bytes.val < 2147483648 ∧
      row.send_cold.ts_bytes_at.val ≤ row.now.val ∧ tsState inc.agreed inc.proto = none ∧
      (ourSyns inc.proto).any (fun s => !s.tsValues.isEmpty) = true)
    (hmay : ecnMayMark (inc.proto ++ [.received
      (crossingDecision { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
        rs.queued)]) = true → ecnMayMark inc.proto = true)
    (hquiet : row.ecn.ece_owed = false ∧ ectEver inc.proto = false) :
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
  have hle : row.now.val ≤ eff.val := by
    have := hRel.clock_inv.row_now_le at_ row hslot
    rw [F.eff_eq]; omega
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨hsa, hrst, hpass⟩ := crossing_spec_facts hcross
  obtain ⟨k, rfl, RF, hcold, hch⟩ := finalRow_of (bufLaw laws) (bytes := segIn.bytes) (queued := rs.queued)
    crossing hece hfin hseg hws hle hsr env.una_iss hsa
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
  have hseq : (arrOf srcA dstA segIn seg).arrival.segment.header.seq = UInt32.ofNat row.recv.irs.val := by
    show seg.header.seq = UInt32.ofNat row.recv.irs.val
    have hw : sg.seq.val = row.recv.irs.val % 4294967296 := TcpLayerSegmentOut.wire_val _ _ crossing.peer
    rw [hseg.seq, TcpLayerArrive.ofNat32_eq, hw, Nat.mod_mod]
  have hmatch' := finalRow_rowMatchesInc (l := l) (nm := slotRecordId at_ row) (m := segIn.ip) L hm RF
    ha_mss ha_r ha_s ha_ts ha_paws hest hpass rfl env.ts_now env.ts_some env.ts_sync rfl rfl hseq hrst
    env.recv_win env.send_span rfl hmay hquiet (fun hT => hfresh hT.2.1 hT.1)
  exact TcpLayerTopHandshakeSynRecvCrossingRow.finalRow_procRowOk hRows hNB hslot hcs_nm hm RF hcold hch
    (by show s.clock.val ≤ s2.clock.val; rw [F.clock2, F.eff_eq]; omega) hpass hmatch'

#print axioms synRecvCrossing_procRowOk

end TcpLayerTopHandshakeSynRecvCrossingRowStep
