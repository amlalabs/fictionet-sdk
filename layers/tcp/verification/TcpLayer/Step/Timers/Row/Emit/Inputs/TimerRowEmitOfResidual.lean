import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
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
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.EmitObsKeptBase
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowEmitStepResidual
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.Row.Emit.TimerRowEmit
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowBounds_of_rowsInv rowMatchesInc_frame
  Inc.appendOwn appendOwn_entries appendOwn_proto NonOpenOf hostQuiet_kept)
open TcpLayerTopFrameHost (SlotStep)
open TcpLayerTopFrameHostRows (ChangedRows)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue)
open TcpLayerTopRowsInvPlus (RecordsInv recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry)
open TcpLayerTopTimersSendEndpoint (SentEndpointObl)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitCallsEvs AuxTraceChainOk RowEmitInputs timer_row_emit)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitInputs

variable {cookieKey : Option TcpCookieKey}

section SendLocalAndWire

variable {cookieKey : Option TcpCookieKey}

@[simp] theorem emitSendLocal_ipOptionSize {B E : Type} (a : Agreed) (p : List Event)
    (row : conn.Conn B E) (planSeq : U64) (seg : Segment) :
    (emitSendLocal a p row planSeq seg).ipOptionSize = 0 := rfl

end SendLocalAndWire

section FrameAndRecords

variable {cookieKey : Option TcpCookieKey}

@[simp] theorem auxTraceChainOk_emitAuxNil {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (t : Nat) :
    AuxTraceChainOk cfgOf secret net cfg a tr t emitAuxNil := trivial

/-- Unconditional preservation of `RowReads.challenge_sync` across `Layer.emit` when
`row'.state = row.state` (`SentCorePreserved.now_eq`, `SentCorePreserved.challenge_eq`). -/
theorem challengeSync_after_emit_same_state {Bf Rn : Type}
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {tx : Tx} {more : SendMore}
    (hrd : RowReads row inc)
    (hcore : SentCorePreserved row row')
    (hst : row'.state = row.state) :
    let inc2 := Inc.appendOwn inc [.entry (.sent tx more)]
    HasFourTuple row'.state →
      row'.challenge.window_ms.val ≤ row'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), row'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc2.agreed
          (entries inc2.log) row'.challenge.window_ms.val := by
  dsimp only [TcpLayerTopFrame.appendOwn_agreed]
  rw [appendOwn_entries]
  exact TcpLayerTopRowReads.challengeSync_of_append hrd.challenge_sync hst
    (Nat.le_of_eq (congrArg UScalar.val hcore.now_eq.symm)) hcore.challenge_eq

end FrameAndRecords

section ResidualAndAssembly

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- Host-wide residual bundle quantified over prepared row steps. -/
structure RowEmitResidual
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) : Prop where
  step :
    ∀ {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {at_ : Usize}
      {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
      {out out' : Slice U8} {seg : TcpProtoSpec.Segment},
      let nm := slotRecordId at_ row
      let net := rowNet row.ends.network
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
      RowsInv mem laws config key cookieKey s' cs l →
      NotBeforeInv mem laws s' cs l →
      DueInv mem laws s' cs l →
      SlotSome mem s' at_ row →
      SlotSome mem s'' at_ row' →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows →
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) →
      s''.clock = s'.clock →
      s''.reports_owed = s'.reports_owed →
      s''.advice_owed = s'.advice_owed →
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      TcpLayerSegmentFin.FinOk row s'.built.plan →
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan →
      row.now = s'.clock →
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') →
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' →
      SentCorePreserved row row' →
      cs nm = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l nm row inc →
      TcpProtoSpec.Encodes net seg (tcpOcts out'.val) →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      (∃ h, TcpLayerTopInv.TcpTopRel mem laws config key cookieKey s' l h) →
      (∃ (s0 : Tcp M Bf Rn Rw Ow) (now0 : U64),
        (tcpTakes mem).LayerInst.prepare s0 now0 = ok (some hd, s')) →
      s'.prepared = .Row at_ →
      RowEmitStepResidual mem laws config key cookieKey s' s'' cs l at_ row row' init inc hd out' seg

variable {M Bf Rn Rw Ow : Type}

/-- **Build verbatim `RowEmitInputs` from `RowEmitResidual`** (discharging `loc`, `aux = []`,
`keptObs`, port alignment, `rst = false`, `AuxTraceChainOk`, and `Obs.Kept` automatically). -/
theorem rowEmitInputs_of_residual
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitResidual mem laws config key cookieKey) :
    RowEmitInputs mem laws config key cookieKey := by
  refine { step_of_prepared := ?_ }
  intro s' s'' cs l at_ row row' init inc hd out out' seg
    nm _net t more
    hR hRows hNB hDue hslot hslot'' hcnt hother hclk hro hao
    ready hfinOk hspan hnow hwr hsent hcore hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel
  have hstep := res.step hR hRows hNB hDue hslot hslot'' hcnt hother hclk hro hao
    ready hfinOk hspan hnow hwr hsent hcore hcs_nm hrm0 hencs hseq hack hdlen hsyn hfin hrelE hprep hsel
  have hpair_eq := hrm0.pair_eq ready.live
  have hbuf : ∃ st, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref
      row.send_buffer.storage = ok st :=
    ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩
  obtain ⟨hsrcPort, hdstPort, hrst_bit, _⟩ :=
    emit_ports_from_pair mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built hd.len out out' seg inc.pair ready hspan hbuf hpair_eq hwr hencs
  have hno_rst : seg.header.flags.rst = false := hrst_bit.trans hstep.no_rst_bit
  exact ⟨emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg,
    emitAuxNil, emitBaseKeptObs,
    hsrcPort, hdstPort, hno_rst,
    (fun _ hk => by simp [emitAuxNil] at hk),
    hstep.valid_sent, hstep.sent_obl,
    (fun hsyn hpassive => hstep.syn_ack_ts hsyn (by simpa using hpassive)),
    trivial, hstep.reopens_ok,
    emit_obs_kept_base nm l inc t _ more,
    hstep.touched_holds, hstep.post_slot⟩

/-- Direct producer matching `TcpLayerTopAssemblyDischarges.timerRowEmit` verbatim from
`RowEmitResidual`. -/
theorem timer_row_emit_of_residual
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (res : RowEmitResidual mem laws config key cookieKey)
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (out : Slice U8) (hout : out.length = hd.len.val)
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
      TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ es')
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock (l ++ es) now) es' ∧
      OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (timer_row_emit (rowEmitInputs_of_residual res) now hd at_ rel prep selected rel' out hout)

end ResidualAndAssembly

#print axioms challengeSync_after_emit_same_state
#print axioms rowEmitInputs_of_residual
#print axioms timer_row_emit_of_residual
end TcpLayerTopTimersRowEmitInputs
