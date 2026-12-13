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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Assembly.RowEmitStepOfMinimal
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Flags
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Inv.PathRetry.Host
import TcpLayer.Lemmas.Cookie.Tag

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

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Build

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The context of a row emit**, from the step's hypotheses. -/
theorem emitRecCtx_of
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRowsP : RowsInvPlus mem laws config key cookieKey deviceMtu s' cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s' cs l)
    (hDue : DueInv deviceMtu mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows)
    (hother : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j)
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
    (hrm0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hencs : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val))
    (hseq : seg.header.seq = UInt32.ofNat s'.built.plan.seq.val)
    (hack : seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (hdlen : seg.data.length = s'.built.plan.text.val)
    (hsyn : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1)
    (hfin : seg.header.flags.fin = s'.built.plan.flags.val.testBit 0)
    (hrel : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key cookieKey deviceMtu s' l h)
    (hprepare : ∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (hselected : s'.prepared = .Row at_)
    (htw_live : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c) :
    ∃ end1, EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg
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
    (hRowsP.path hslot (by rw [hcs_nm]; simp))
    (TcpLayerPathRetry.RowsInvPlus.retry hRowsP hslot hft (by rw [hcs_nm]; simp))
    (hRows.slot_wf at_ row hslot).planning.bounds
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
