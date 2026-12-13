import TcpProtoSpec.Progress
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
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Assembly.RowEmitStepResidualOfMinimal
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs RowAgree rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep deviceMtu slot_after slot_before
  active_before active_after recordId_eq)
open TcpLayerTopFrameHostRows (ChangedRows nextStart_ne_listen)
open TcpLayerTopFrameHostDue (ChangedNotBefore deviceMtu ChangedDue deviceMtu NoNewAck)
open TcpLayerTopRowsInvPlus (RecordsInv deviceMtu RowRecords deviceMtu RowsInvPlus TcpTopInvPlus
  recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersBurstSent (PlanFacts SentCursor sent_cursor sent_retransmit_timer
  sent_retransmit_armed sent_retransmit_armed_of_finite_hold sent_established_fin_frame)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl endpointTraceUntimed_and_noPending_snoc_sent)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore emitCallsEvs
  AuxTraceChainOk prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_held_ok
  emitSendLocal_receiveState_snoc emitSendLocal_window_syn emitSendLocal_window_nonSyn
  write_ports_rst_and_data emit_ports_from_pair emit_open_local_addr emit_ipFields_of_routeFree
  emit_ipFields_of_kept emit_open_source_sel_of_no_wildcard emit_locAddr_of_consistent
  emit_finAfter_obl emit_isn_non_first_syn emit_isn_seated_at_clock emit_sendUrg_of_inactive
  emit_sentObl_nonStream reopenOkUntimed_snoc_sent_opened emitAuxNil emitBaseKeptObs
  emit_obs_kept_base sentCore_four_not_tw rowPathCong_after_emit
  rowSackCong_after_emit RowEmitStepResidual recordsInv_after_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section ValidSentAndMinimalResidual

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **Build `RowEmitStepResidual`** for one prepared row emit from the step's own hypotheses
(producing `SentCursor` via `sent_cursor` and `SentPost` via `sent_post_spec`), given the row's
`RowReads` (from `RowsInvPlus`). -/
theorem rowEmitStep_of_minimal
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {out out' : Slice U8} {seg : TcpProtoSpec.Segment}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s' cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s' cs l)
    (hDue : DueInv deviceMtu mem laws s' cs l)
    (hslot : SlotSome mem s' at_ row)
    (hslot'' : SlotSome mem s'' at_ row')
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
    (hrelE : ∃ h, TcpLayerTopInv.TcpTopRel mem laws config key cookieKey deviceMtu s' l h)
    (hprep : ∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
      (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s'))
    (hsel : s'.prepared = .Row at_)
    (hreads : RowReads deviceMtu row inc)
    (hrecRow : RowRecovery row inc)
    (hsackRow : RowSackCong (runsLaw laws) row inc)
    (htw_live : ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c)
    (hpathRow : RowPathCong deviceMtu row inc)
    (hpathRetry : TcpLayerPathRetry.RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log))
    (hflightWf : RowFlightWf (runsLaw laws) row) :
    RowEmitStepResidual mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out' seg := by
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
  exact rowEmitStepResidual_of_minimal hR hRows hNB hDue hslot hslot'' hclk ready hfinOk hspan
    hnow hwr hsent hcore hcur hpost hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel
    hreads hrecRow hsackRow htw_live hpathRow hpathRetry hflightWf

end ValidSentAndMinimalResidual

#print axioms rowEmitStep_of_minimal

end TcpLayerTopTimersRowEmitResidual
