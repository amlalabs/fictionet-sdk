import TcpLayerTopRowsInvPlusPrepareEmitDefs

/-! # TcpLayerTopRowEmitRecordsCtx: the context of one row emit, for the changed row's records

`EmitRecCtx` bundles every fact the row-emit step has about one `Layer.emit` of a prepared row
(`output.Conn.write` then `output.Conn.sent`, the segment `tx` appended to the row's log as
`.sent tx more`): the step's hypotheses, the `sent` cursor and post-state (`sent_post_spec`), the
plan facts of `prepare`, and the minimal residual's step results (`RowEmitStepResidual`, and the
row's `RowMatchesInc` after the emit). `emitRecCtx_of` builds it. The records lemmas
(`RowRecovery`, `RowReads` after the emit) read it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn)
open TcpLayerTopRowsInvPlus (RowsInvPlus)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore emitCallsEvs)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitAuxNil RowEmitStepResidual
  rowMatchesInc_after_emit)
open TcpLayerTopTimersRowEmitResidual (SentPost PlanFlagFacts HeldBelow sent_post_spec
  prepare_row_plan_facts rowEmitStep_of_minimal)
set_option autoImplicit false

namespace TcpLayerTopRowEmitRecords

/-- Every fact of one row emit that the changed row's records read. `tx` and `more` are the
appended send (`htx`, `hmore`); `end1` is the end of the segment's sequence space. -/
structure EmitRecCtx {M Bf Rn Rw Ow Ls : Type}
    (mem : memory.Memory M Bf Rn Rw Ow Ls) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' s'' : Tcp M Bf Rn Rw Ow Ls) (cs : Nat → List (Inc Msg))
    (l : List (CallsEv Msg)) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (out out' : Slice U8) (seg : TcpProtoSpec.Segment) (tx : Tx) (more : SendMore)
    (end1 : U64) : Prop where
  htx : tx =
    { t := s'.clock.val
      seg := seg
      bytes := tcpOcts out'.val
      ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
      dontFragment := true
      loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
      isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
  hmore : more = rowSendMore row inc.pair
  hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs
  hRowsP : RowsInvPlus mem laws config key s' cs l
  hNB : NotBeforeInv mem laws s' cs l
  hDue : DueInv mem laws s' cs l
  hslot : SlotSome mem s' at_ row
  hslot'' : SlotSome mem s'' at_ row'
  hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows
  hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j
  hclk : s''.clock = s'.clock
  ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len
  hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan
  hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan
  hnow : row.now = s'.clock
  hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out')
  hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row'
  hcore : SentCorePreserved row row'
  hcs_nm : cs (slotRecordId at_ row) = init ++ [inc]
  hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc
  hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val)
  hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val
  hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val
  hdlen : seg.data.length = s'.built.plan.text.val
  hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1
  hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0
  hrel : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h
  hprepare : ∃ (s0 : Tcp M Bf Rn Rw Ow Ls) (now0 : U64),
    (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s')
  hselected : s'.prepared = .Row at_
  /-- The row has its four-tuple (`PreparedRowReady.live`). -/
  hfour : HasFourTuple row.state
  /-- The `sent` cursor and post-state (`sent_post_spec`). -/
  hcur : SentCursor row s'.built.plan row' end1
  hpost : SentPost (bufLaw laws) row row' s'.built s'.clock end1
  /-- The plan facts of `prepare` (`prepare_row_plan_facts`). -/
  hplan : PlanFlagFacts row s'.built.plan ∧
    HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan
  /-- The minimal residual's step results. -/
  hbase : RowEmitStepResidual mem laws config key s' s'' cs l at_ row row' init inc hd out' seg
  /-- The row matches its log after the emit. -/
  hrm' : RowMatchesInc (bufLaw laws) (runsLaw laws)
    (l ++ emitCallsEvs (slotRecordId at_ row) inc.pair s'.clock.val tx more emitAuxNil)
    (slotRecordId at_ row) row' (Inc.appendOwn inc [.entry (.sent tx more)])

section Build

variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The context of a row emit**, from the step's hypotheses. -/
theorem emitRecCtx_of
    {s' s'' : Tcp M Bf Rn Rw Ow Ls} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRowsP : RowsInvPlus mem laws config key s' cs l)
    (hNB : NotBeforeInv mem laws s' cs l)
    (hDue : DueInv mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hclk : s''.clock = s'.clock)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hfinOk : TcpLayerSegmentFin.FinOk row s'.built.plan)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row s'.built.plan)
    (hnow : row.now = s'.clock)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out'))
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row')
    (hcore : SentCorePreserved row row')
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hrm0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hdlen : seg.data.length = s'.built.plan.text.val)
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hrel : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key s' l h)
    (hprepare : ∃ (s0 : Tcp M Bf Rn Rw Ow Ls) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (hselected : s'.prepared = .Row at_)
    (htw_live : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c) :
    ∃ end1, EmitRecCtx mem laws config key s' s'' cs l at_ row row' init inc hd out out' seg
      { t := s'.clock.val
        seg := seg
        bytes := tcpOcts out'.val
        ect := ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
        dontFragment := true
        loc := emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg
        isnChosenAt := TcpLayerTopTimersRowEmit.emitIsnChosenAt row seg }
      (rowSendMore row inc.pair) end1 := by
  have hRows := hRowsP.1
  have hft : HasFourTuple row.state := ready.live
  have hwf0 := hRows.slot_wf at_ row hslot
  have := hwf0.ack_delay_le
  have := hwf0.challenge_le
  have := hwf0.early_rows
  have := hwf0.keep_alive_ms_ok
  have := hwf0.recv_storage
  have := hwf0.sacked_rows
  have := hwf0.send_storage
  have := hwf0.user_timeout_ms_ok
  have w_rb := hwf0.recv_ring
  have w_ft0 := hwf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, f_rsh, _, _, f_nxt_ed, f_ed_1g, f_ed_sh, f_ed_lim,
    _, _, _, _, _, _, _, _, _, _, _, f_ed_rm, _, _, _, _, _⟩ := w_ft0 hft
  have hka_off : row.settings.keep_alive_ms = seq.FAR → row.incarnation.keep_alive_owed = conn.KeepAlive.No :=
    (hNB.idle_deadlines_exact at_ row hslot).2.1
  obtain ⟨end1, hcur, hpost⟩ := sent_post_spec (bufLaw laws) (runsLaw laws) row row' s'.built hd.len s'.clock
    ready (hRows.cold_mask_sound at_ row hslot) w_rb f_rsh f_ed_rm f_ed_1g f_ed_sh
    f_nxt_ed f_ed_lim hka_off hspan hsent
  have hbase := rowEmitStep_of_minimal hR hRows hNB hDue
    hslot hslot'' hclk ready hfinOk hspan hnow hwr hsent hcore
    hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrel hprepare hselected
    (hRowsP.reads hslot (by rw [hcs_nm]; simp))
    ((hRowsP.2 at_ row hslot).last inc (by rw [hcs_nm]; simp)).1
    (hRowsP.sack hslot (by rw [hcs_nm]; simp)) htw_live
  have hplan : PlanFlagFacts row s'.built.plan ∧
      HeldBelow mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row s'.built.plan := by
    obtain ⟨s0, now0, hp⟩ := hprepare
    exact prepare_row_plan_facts laws now0 hd at_ row hp hselected hslot
  have hrm' := rowMatchesInc_after_emit hRows hslot hrm0 hcore hbase.touched_holds
  exact ⟨end1, rfl, rfl, hR, hRowsP, hNB, hDue, hslot, hslot'', hcnt, hother, hclk, ready, hfinOk,
    hspan, hnow, hwr, hsent, hcore, hcs_nm, hrm0, hencs, hseq, hack, hdlen, hsyn, hfin, hrel,
    hprepare, hselected, hft, hcur, hpost, hplan, hbase, hrm'⟩

end Build

end TcpLayerTopRowEmitRecords
