import TcpLayerTopAssemblyDischarges
import TcpLayerTopTimersRowUnsent
import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersIdleRestart
import TcpLayerTopTimersTickHeldFuture
import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopHandshakeSynSentEstTextUrg
import TcpLayerTopHandshakeSynRecvCrossingStep

/-! # End-to-End Phase-2 / Phase-4 Live Join (`TcpLayerTopAssemblyPhase4Join`)

Standalone composer module wiring the five Phase-2 / Phase-4 discharge modules
into `TcpLayerTopAssemblyDischarges` without modifying existing modules:

1. `TcpLayerTopTimersRowUnsent.timerRowUnsent_of_cond`: replaces `timerRowUnsent`
   with `HostLinkMtuZero` and the per-segment `UnsentSentCond` obligation.
2. `TcpLayerTopTimersTickResidual`: replaces `timerTickRecordResidual` and
   `timerDeferredHostInputs` with `TickRecordSoundResidual` and
   `DeferredOriginResidual` (`tickRecordInputs_of_sound_residual`,
   `tickDeferredReceipt_of_plus_residual`, `prepareStep_of_sound_tick_residuals`,
   `phaseFourTimers_of_sound_tick_residuals`).
3. `TcpLayerTopTimersIdleRestart.idleRestartReceipt_plus`: replaces
   `timerIdleRestart` with `IdleRestartTriggerResidual`, discharging `smssCap`
   and the CLOSING half (`RowReads.closing_no_text`) from `RowsInvPlus`.
4. `TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus`: replaces
   `timerHeldFuture` with `NoUnansweredOneSmssEce`.
5. `TcpLayerTopDataArriveQuietInputs`: replaces `dataQuietGoInputs` with
   `DataQuietGoInputsResidual` (`dataQuietGoInputs_of_inputsResidual`) in
   `tcp_meets_rfc_plus_joined`, and also exports the `TcpTopInvPlus` Phase-2
   join `tcp_meets_rfc_plus_joined_dataPlus` via
   `dataArrive_plus_of_due_and_residual` (`DataQuietGoResidual`).

Also exports the handshake leaf/crossing composers
`synAckTextArriveOk_joined` and `synRecvCrossingArm_joined`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopPhases
open TcpLayerTopAssembly
open TcpLayerTopAssemblyDischarges

set_option autoImplicit false

namespace TcpLayerTopAssemblyPhase4Join

section Helpers

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- The trigger part of `IdleRestartStepResidual` on the `PLAN_AGAIN` (`plan.text > 0`)
branch under `RowsInvPlus`: `smssCap` and the CLOSING half are discharged by
`idleRestartReceipt_plus` (the latter from `RowReads.closing_no_text`). -/
def IdleRestartPlusResidual {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row restarted : conn.Conn Bf Rn} {plan : output.Plan} {now : U64}
    {inc : Inc Msg},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
    SlotSome mem s i row →
    output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (.Segment plan) →
    plan.text > 0#u64 →
    output.Conn.restart_after_idle mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (TcpLayerTopTimersChosen.effNow s now) =
        ok (true, restarted) →
    (cs (slotRecordId i row)).getLast? = some inc →
    TcpLayerTopTimersIdleRestart.IdleRestartTriggerResidual inc.agreed (entries inc.log)

/-- Assemble `TcpLayerTopTimersOfferRow.IdleRestartReceipt` from `plusRecords` and
`IdleRestartPlusResidual` using `TcpLayerTopTimersIdleRestart.idleRestartReceipt_plus`. -/
theorem timerIdleRestart_of_plus_residual {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (idleResidual : IdleRestartPlusResidual mem laws config key) :
    TcpLayerTopTimersOfferRow.IdleRestartReceipt mem laws config key := by
  intro s cs l h i row restarted back plan now hRel hR hRows hnb hdue hslot hmut hclk _ _ _
    hplan hpos hrun
  have hPlus : TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l :=
    ⟨hRows, plusRecords hRel hR hRows⟩
  obtain ⟨esIdle, cs', hRel', hR', hPlus', hnb', hdue', hAt, hOnTime⟩ :=
    TcpLayerTopTimersIdleRestart.idleRestartReceipt_plus now hRel hR hPlus hnb hdue hslot hmut
      hclk hplan hpos hrun
      (fun inc hlast => idleResidual hRel hR hPlus hslot hplan hpos hrun hlast)
  exact ⟨esIdle, cs', hRel', hR', hPlus'.rows, hnb', hdue', hAt, hOnTime⟩

/-- Per-segment `UnsentSentCond` obligations on `Prepared.Row` under `HostLinkMtuZero`. -/
def TimerRowUnsentCond {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Type :=
  ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (f : Nr),
    TcpTopRel mem laws config key s l h →
    (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s') →
    s'.prepared = Prepared.Row at_ →
    TcpTopRel mem laws config key s' (l ++ es) h →
    ∀ {row after row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
      {init : List (Inc Msg)} {inc : Inc Msg} {out' : Slice U8} {seg : TcpProtoSpec.Segment}
      {tos : U8} {hop : Option U8} {endSeq : U64} {s'' : Tcp M Bf Rn Rw Ow},
      SlotSome mem s' at_ row →
      TcpLayerTopTimersBurstHost.PreparedRowReady
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      tx_ip_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan = ok (tos, hop) →
      send_of_with row.ends.network hd.len tos hop = ok hd.requested →
      out'.length = hd.len.val →
      TcpProtoSpec.Encodes net⟦row.ends.network⟧ seg ⟪out'.val⟫ →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      output.Conn.sent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built
          (TcpLayerTopTimersChosen.effNow s' now) = ok after →
      SlotSome mem s'' at_ row' →
      TcpLayerTopTimersBurstSent.SentCursor row s'.built.plan after endSeq →
      row' = { after with incarnation.send_cold :=
        { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } } →
      s''.clock = TcpLayerTopTimersChosen.effNow s' now →
      cs (slotRecordId at_ row) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc →
      TcpLayerTopTimersRowUnsent.UnsentSentCond mem laws config key s' s'' cs init l es now
        at_ row row' inc out' seg tos hop f

/-- Assemble the `timerRowUnsent` obligation from `HostLinkMtuZero` and `TimerRowUnsentCond`
via `TcpLayerTopTimersRowUnsent.timerRowUnsent_of_cond`. -/
theorem timerRowUnsent_of_cond_live {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h → TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem laws config key) :
    ∀ {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
      (at_ : Usize),
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      TcpTopRel mem laws config key s l h →
      m.LayerInst.prepare s now = ok (some hd, s') →
      s'.prepared = .Row at_ →
      TcpTopRel mem laws config key s' (l ++ es) h →
      ∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
        TcpTopRel mem laws config key s'' (l ++ es ++ es')
          (h ++ [.down (.request hd.requested), .unsent f]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) := by
  dsimp only
  intro s s' l es h now hd at_ hRel hprep hsel hRel' f
  exact TcpLayerTopTimersRowUnsent.timerRowUnsent_of_cond now hd at_ hRel hprep hsel hRel'
    (hostLinkMtuZero hRel') f (timerRowUnsentCond now hd at_ f hRel hprep hsel hRel')

/-- Unified `PrepareStep` composer wiring `TickRecordSoundResidual`, `DeferredOriginResidual`,
`NoUnansweredOneSmssEce`, `IdleRestartPlusResidual`, `OfferRowResidual`, `RowEmitResidual`,
and `HostLinkMtuZero` + `TimerRowUnsentCond`. -/
theorem prepareStep_of_plus_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem laws config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h → TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem laws config key) :
    PrepareStep mem laws config key :=
  TcpLayerTopTimersTickResidual.prepareStep_of_sound_tick_residuals mem plusRecords tickSound
    originResidual
    (TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus plusRecords noUnansweredEce)
    (timerIdleRestart_of_plus_residual plusRecords idleResidual)
    timerOfferRowResidual
    (TcpLayerTopTimersRowEmitInputs.rowEmitInputs_of_residual timerRowEmitResidual)
    (timerRowUnsent_of_cond_live hostLinkMtuZero timerRowUnsentCond)

/-- Unified `Phase4Timers` composer powered by `prepareStep_of_plus_joined`. -/
theorem phaseFourTimers_of_plus_joined {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l →
      TcpLayerTopRowsInvPlus.RecordsInv laws s cs)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickResidual.TickRecordSoundResidual laws cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem laws config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem laws config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem laws config key s l h → TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem laws config key) :
    Phase4Timers mem laws config key :=
  TcpLayerTopPhases.phase_four_timers
    (prepareStep_of_plus_joined plusRecords tickSound originResidual noUnansweredEce idleResidual
      timerOfferRowResidual timerRowEmitResidual hostLinkMtuZero timerRowUnsentCond)

/-- End-to-end `MeetsRfc` composition on `TcpLayerTopRowsInvPlus.TcpTopInvPlus` wiring all five
Phase-2 and Phase-4 residual modules (`DataQuietGoInputsResidual`, `TickRecordSoundResidual`,
`DeferredOriginResidual`, `NoUnansweredOneSmssEce`, `IdleRestartPlusResidual`,
`OfferRowResidual`, `RowEmitResidual`, `HostLinkMtuZero`, `TimerRowUnsentCond`) into
`TcpLayerTopAssemblyDischarges`. -/
theorem tcp_meets_rfc_plus_joined {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (dataDeferredControl : TcpLayerTopDataArriveDueClose.DataDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataQuietGoInputsResidual : TcpLayerTopDataArriveQuietInputs.DataQuietGoInputsResidual)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let plusRec := fun {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_ : RowsInv mem laws config key s cs l) => (plusRecords rel reads).2
  have hprep : PrepareStep mem laws config key :=
    prepareStep_of_plus_joined plusRec
      (fun now rel slot => (tickSound now rel slot).toTickRecordCoreResidual)
      originResidual noUnansweredEce idleResidual
      timerOfferRowResidual timerRowEmitResidual hostLinkMtuZero timerRowUnsentCond
  have hprepTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now rel
    obtain ⟨o, s', _, run, _⟩ := hprep now rel
    exact ⟨o, s', run⟩
  have htickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now) := by
    intro s l h cs now i row rel reads slot
    exact TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus now rel reads
      (plusRecords rel reads) slot (tickSound now rel slot)
  have htickDeferred : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key :=
    TcpLayerTopTimersTickResidual.tickDeferredReceipt_of_plus_residual mem plusRec originResidual
      (TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus plusRec noUnansweredEce)
  exact tcp_meets_rfc_plus_of_close_plus mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    icmpArrive
    handshakeTransport
    (fun now row la lp ra rp data out rel =>
      TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel)
    (fun now row lp bound data out rel =>
      TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel)
    (dataArrive_of_rowReads_live hprepTotal htickInputs htickDeferred dataDeferredControl
      rowReads (TcpLayerTopDataArriveQuietInputs.dataQuietGoInputs_of_inputsResidual
        dataQuietGoInputsResidual))
    (closeInputs_plus_of_rowReads_live hprepTotal rowReads closeGoInputs peerFinGoInputs
      htickInputs htickDeferred closingDueDeferredControl peerFinDeferredControl)
    hprep
    records

/-- Thread `TcpLayerTopRowsInvPlus.TcpTopInvPlus` directly through `MeetsRfc` when Phase 2 is
supplied as `TcpLayerTopDataArriveQuietInputs.DataArrivePlus` on `TcpTopInvPlus`. -/
theorem tcp_meets_rfc_plus_of_data_close_plus {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openActive : OpenActive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (openPassive : OpenPassive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (dataArrivePlus : TcpLayerTopDataArriveQuietInputs.DataArrivePlus mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (closeInputsPlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      IsPhase3Arrival mem s b →
      TcpLayerTopCloseArrivalRoute.CloseArrivalInputs mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (prepare : PrepareStep mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  classical
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let p1 := phase_one_handshake icmpArrive handshakeTransport openActive openPassive
  let p4 := phase_four_timers prepare
  refine ⟨TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key,
    TcpLayerTopRowsInvPlus.tcp_new_inv_plus hBuf hRuns hRows hOwed config arenas key s₀ start, ?_⟩
  refine
    { kept := fun hRel => hRel.toRel.kept
      arrive := fun {s l h} now b hRel => by
        cases b with
        | ProbeDue p pn =>
          obtain ⟨a, s', ha, hh, ⟨es, hr, hat, hon, hhe, hrf⟩ | h2⟩ :=
            TcpLayerTopRowsInvPlusArrive.arrive_probe_due_plus now p pn hRel
          · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
          · exact ⟨a, s', ha, hh, Or.inr h2⟩
        | Upward u =>
          have hnotProbe : ∀ p pn, (fictionet_interface_datagrams.Up.Upward u : Bl) ≠ .ProbeDue p pn :=
            fun _ _ h0 => by cases h0
          have hObl : ArriveObl mem laws config key s l h now (.Upward u) := by
            by_cases h2 : IsPhase2Arrival mem s (.Upward u)
            · exact dataArrivePlus now (.Upward u) hRel h2
            · by_cases h3 : IsPhase3Arrival mem s (.Upward u)
              · exact TcpLayerTopCloseArrivalRoute.arrive_phase_three now (.Upward u) hRel.toRel h3
                  (closeInputsPlus now (.Upward u) hRel h3)
              · exact p1.arrive_handshake now (.Upward u) hRel.toRel ⟨h2, h3⟩
          obtain ⟨a, s', ha, hh, hdisj⟩ := hObl
          rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
          · let hRel' := records.arrive hnotProbe hRel ha hr
            refine ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hRel', hat, hon, ?_, ?_⟩⟩
            · intro hheld
              obtain ⟨hdrop, hheldPart⟩ := hhe hheld
              obtain ⟨s1, es1, hrel1, hr1, hat1, hon1⟩ := hdrop
              refine ⟨⟨s1, es1, hrel1, records.release hRel' hrel1 hr1, hat1, hon1⟩, ?_⟩
              obtain ⟨o, hheldEq, hheldCases⟩ := hheldPart
              refine ⟨o, hheldEq, fun x hx => ?_⟩
              obtain ⟨⟨s2, es2, hrel2, hr2, hat2, hon2⟩, hback⟩ := hheldCases x hx
              refine ⟨⟨s2, es2, hrel2, records.release hRel' hrel2 hr2, hat2, hon2⟩, ?_⟩
              intro why hwhy
              obtain ⟨k, hkr, s3, es3, hrel3, hr3, hat3, hon3⟩ := hback why hwhy
              exact ⟨k, hkr, s3, es3, hrel3, records.release hRel' hrel3 hr3, hat3, hon3⟩
            · intro x hup why hwhy
              obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hup why hwhy
              exact ⟨s'', es', href, records.refused hRel' href hr'', hat', hon'⟩
          · rcases h2 with ⟨ha', howes, hctrl, es, hr, hat, hon⟩
            exact ⟨a, s', ha, hh, Or.inr ⟨ha', howes, hctrl, es,
              records.arrive hnotProbe hRel ha hr, hat, hon⟩⟩
      call := fun {s l h} now q _ hRel => by
        rcases q with ⟨c, data, out⟩
        cases c with
        | OpenActive row la lp ra rp =>
          exact records.call_open_active now row la lp ra rp data out hRel
        | OpenPassive row lp bound =>
          exact records.call_open_passive now row lp bound data out hRel
        | Send nm urgent =>
          exact TcpLayerTopDataSend.call_send_plus now nm urgent data out hRel
        | Receive nm =>
          exact TcpLayerTopDataRecv.call_receive_plus now nm data out hRel
        | Close nm =>
          exact TcpLayerTopCloseCall.call_close_plus now nm data out hRel
        | Abort nm =>
          exact TcpLayerTopCloseAbort.call_abort_plus now nm data out hRel
        | Status nm =>
          exact records.call_status now nm data out hRel
        | Set nm setting =>
          exact records.call_set now nm setting data out hRel
      pull := fun now hRel => by
        obtain ⟨p, s', es, hpull, hr, hat, hon, hrf⟩ :=
          TcpLayerTopClosePullStep.pull_step now hRel.toRel
        let hRel' := records.pull hRel hpull hr
        refine ⟨p, s', es, hpull, hRel', hat, hon, ?_⟩
        intro x hp why hwhy
        obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hp why hwhy
        exact ⟨s'', es', href, records.refused hRel' href hr'', hat', hon'⟩
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now hRel => by
        obtain ⟨o, s', es, hprep, hr, hat, hsome, hnone⟩ := p4.prepare_step now hRel.toRel
        let hRel' := records.prepare hRel hprep hr
        refine ⟨o, s', es, hprep, hRel', hat, ?_, hnone⟩
        intro hd ho
        obtain ⟨hlen, htrue, hon, hemit, hunsent, hdef⟩ := hsome hd ho
        refine ⟨hlen, htrue, hon, ?_, ?_, ?_⟩
        · intro out hout
          obtain ⟨s'', out', es', he, hlen', hr'', hat', hon'⟩ := hemit out hout
          exact ⟨s'', out', es', he, hlen', records.emit hRel' he hr'', hat', hon'⟩
        · intro f
          obtain ⟨s'', es', hu, hr'', hat', hon'⟩ := hunsent f
          exact ⟨s'', es', hu, records.unsent hRel' hu hr'', hat', hon'⟩
        · obtain ⟨s'', es', hd', hr'', hat', hon'⟩ := hdef
          exact ⟨s'', es', hd', records.deferred hRel' hd' hr'', hat', hon'⟩
      unblocked := fun hRel => by
        obtain ⟨s', hu, hr⟩ := p4.unblocked_step hRel.toRel
        exact ⟨s', hu, records.unblocked hRel hu hr⟩
      wake := fun hRel => p4.wake_step hRel.toRel
      progress := by
        obtain ⟨rank, burst, h1, h2, h3, h4, h5, h6⟩ := p4.progress_step
        exact ⟨rank, burst,
          fun now s' hRel => h1 now s' hRel.toRel,
          fun now s' hRel => h2 now s' hRel.toRel,
          fun now s' hRel => h3 now s' hRel.toRel,
          fun now s' s'' w hRel => h4 now s' s'' w hRel.toRel,
          fun now hd s' out s'' out' hRel => h5 now hd s' out s'' out' hRel.toRel,
          fun now hd s' f s'' hRel => h6 now hd s' f s'' hRel.toRel⟩ }

/-- `TcpTopInvPlus` Phase-2 + Phase-4 end-to-end join using
`TcpLayerTopDataArriveQuietInputs.dataArrive_plus_of_due_and_residual` (`DataQuietGoResidual`,
eliminating both `challengeCountOk` and `unaIssCrossingOffers`) together with all four Phase-4
residual modules. -/
theorem tcp_meets_rfc_plus_joined_dataPlus {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (icmpArrive : IcmpArrive mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (handshakeTransport : HandshakeTransport mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (rowReads : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      HasFourTuple row.state →
      RowMatchesInc (bufLaw ⟨hBuf, hRuns, hRows, hOwed⟩)
        (runsLaw ⟨hBuf, hRuns, hRows, hOwed⟩) L nm row inc →
      TcpLayerTopRowReads.RowReads row inc)
    (dataDuePlus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl),
      TcpLayerTopRowsInvPlus.TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (TcpLayerTopTimersChosen.effNow s now).val ∧
        row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h now b)
    (dataQuietResidual : TcpLayerTopDataArriveQuietInputs.DataQuietGoResidual)
    (closeGoInputs : TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs)
    (peerFinGoInputs : TcpLayerTopCloseArrivePeerFin.PeerFinGoInputs)
    (closingDueDeferredControl : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∀ i (row : conn.Conn Bf Rn) hasFin,
        TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem ⟨hBuf, hRuns, hRows, hOwed⟩
          config key s l b i row hasFin →
        row.state = .Closing →
        TcpLayerTopCloseArriveClosingDueClose.ClosingDeferredDue row (TcpLayerTopTimersChosen.effNow s now) →
        TcpLayerTopTimersTickReturnRun.R2Hit row (TcpLayerTopTimersChosen.effNow s now) →
        s.owed_len = Slice.len ((owedLaw ⟨hBuf, hRuns, hRows, hOwed⟩).view s.owed) →
        ∀ proto dg net bytes decoded seg,
          b = .Upward (.Transport proto dg) →
          fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
          fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded) →
          arrive.seg_of decoded (Slice.len bytes) = ok seg →
          ((seg.flags &&& arrive.RST) != 0#u8) = false →
          (tcpHostForm config.receive_bytes key).controlOnly l
            (tcpReading.below (downs h) (.record (.Upward (.Transport proto dg)))))
    (peerFinDeferredControl : TcpLayerTopCloseArrivePeerFinDue.PeerFinDeferredControl mem
      ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (plusRecords : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l)
    (tickSound : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRecordInputs.TickRecordResidual ⟨hBuf, hRuns, hRows, hOwed⟩ cs i row
        (TcpLayerTopTimersChosen.effNow s now))
    (originResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s cs l →
      ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
        TcpLayerTopTimersTickResidual.DeferredOriginResidual row inc)
    (noUnansweredEce : ∀ {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
      {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
      {inc : Inc Msg},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      TcpLayerTopRowsInvPlus.RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s cs l →
      SlotSome mem s i row →
      (cs (slotRecordId i row)).getLast? = some inc →
      TcpLayerTopTimersTickRtoOk.TickHeldDeferred row s.clock →
      ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row s.clock →
      TcpLayerTopTimersTickHeldFuture.NoUnansweredOneSmssEce inc)
    (idleResidual : IdleRestartPlusResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (timerOfferRowResidual : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      SlotSome mem s i row →
      TcpLayerTopTimersOfferRowInputs.OfferRowResidual row (TcpLayerTopTimersChosen.effNow s now))
    (timerRowEmitResidual :
      TcpLayerTopTimersRowEmitInputs.RowEmitResidual mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (hostLinkMtuZero : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv},
      TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      TcpLayerTopTimersRowUnsent.HostLinkMtuZero s)
    (timerRowUnsentCond : TimerRowUnsentCond mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key)
    (records : RecordsPreserved mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q => do
             let (ans, s', out') ← Tcp.host_call mem s now q.1 q.2.1 q.2.2
             ok ((ans, out'), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8 × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × Slice U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key)
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let plusRec := fun {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (_ : RowsInv mem laws config key s cs l) => (plusRecords rel reads).2
  have hprep : PrepareStep mem laws config key :=
    prepareStep_of_plus_joined plusRec
      (fun now rel slot => (tickSound now rel slot).toTickRecordCoreResidual)
      originResidual noUnansweredEce idleResidual
      timerOfferRowResidual timerRowEmitResidual hostLinkMtuZero timerRowUnsentCond
  have hprepTotal : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64), TcpTopRel mem laws config key s l h →
      ∃ o s', (tcpTakes mem).LayerInst.prepare s now = ok (o, s') := by
    intro s l h now rel
    obtain ⟨o, s', _, run, _⟩ := hprep now rel
    exact ⟨o, s', run⟩
  have htickInputs : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      {cs : Nat → List (Inc Msg)} (now : U64) {i : Usize} {row : conn.Conn Bf Rn},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      SlotSome mem s i row →
      TcpLayerTopTimersTickRtoOk.TickRecordInputs laws config key cs i row
        (TcpLayerTopTimersChosen.effNow s now) := by
    intro s l h cs now i row rel reads slot
    exact TcpLayerTopTimersTickRecordInputs.timerTickRecordInputs_of_rowsInvPlus now rel reads
      (plusRecords rel reads) slot (tickSound now rel slot)
  have htickDeferred : TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key :=
    TcpLayerTopTimersTickResidual.tickDeferredReceipt_of_plus_residual mem plusRec originResidual
      (TcpLayerTopTimersTickHeldFuture.timerHeldFuture_of_rowsInvPlus plusRec noUnansweredEce)
  exact tcp_meets_rfc_plus_of_data_close_plus mem hBuf hRuns hRows hOwed config arenas key s₀
    start
    icmpArrive
    handshakeTransport
    (fun now row la lp ra rp data out rel =>
      TcpLayerTopHandshakeOpen.call_open_active_impl now row la lp ra rp data out rel)
    (fun now row lp bound data out rel =>
      TcpLayerTopHandshakeOpen.call_open_passive_impl now row lp bound data out rel)
    (TcpLayerTopDataArriveQuietInputs.dataArrive_plus_of_due_and_residual dataDuePlus
      dataQuietResidual)
    (closeInputs_plus_of_rowReads_live hprepTotal rowReads closeGoInputs peerFinGoInputs
      htickInputs htickDeferred closingDueDeferredControl peerFinDeferredControl)
    hprep
    records

/-- Helper export: complete `SynAckTextArriveOk` from the URG/FIN/text leaves, with the
proved `facts` (`TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records`) and
`react` (`TcpLayerTopHandshakeSynSentEstReact.synAckReactOk`). -/
theorem synAckTextArriveOk_joined
    (synw : TcpLayerTopHandshakeSynSentEstTextArrive.SynWindowOk)
    (procRow : TcpLayerTopHandshakeSynSentEstTextArrive.SynAckTextProcRowOk)
    (urgProcRow : TcpLayerTopHandshakeSynSentEstTextUrg.SynAckUrgProcRowOk) :
    TcpLayerTopHandshakeSynSentProcess.SynAckTextArriveOk :=
  TcpLayerTopHandshakeSynSentEstTextUrg.synAckTextArriveOk_of_leaves
    TcpLayerTopHandshakeSynSentEstReact.synSentFactsOk_of_records
    TcpLayerTopHandshakeSynSentEstReact.synAckReactOk synw procRow urgProcRow

/-- Helper export: `SynRecvCrossingArm` (`TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm`). -/
theorem synRecvCrossingArm_joined : TcpLayerTopHandshakeSynRecvDispatch.SynRecvCrossingArm :=
  TcpLayerTopHandshakeSynRecvCrossingStep.synRecvCrossingArm

end Helpers

#print axioms timerIdleRestart_of_plus_residual
#print axioms timerRowUnsent_of_cond_live
#print axioms prepareStep_of_plus_joined
#print axioms phaseFourTimers_of_plus_joined
#print axioms tcp_meets_rfc_plus_joined
#print axioms tcp_meets_rfc_plus_of_data_close_plus
#print axioms tcp_meets_rfc_plus_joined_dataPlus
#print axioms synAckTextArriveOk_joined
#print axioms synRecvCrossingArm_joined

end TcpLayerTopAssemblyPhase4Join
