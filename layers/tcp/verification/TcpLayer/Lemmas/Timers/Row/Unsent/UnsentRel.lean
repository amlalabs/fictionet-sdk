import TcpLayer.Lemmas.Timers.Burst.Host
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts
import TcpLayer.Lemmas.Timers.Tick.Row
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Emit.Row
import TcpLayer.Lemmas.Timers.Emit.Sent
import TcpLayer.Lemmas.Timers.Row.Emit
import TcpLayer.Lemmas.Handshake.Conn.Ops
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Send.Endpoint
import TcpLayer.Lemmas.Timers.Reset
import TcpLayer.Lemmas.Data.Ring
import TcpLayer.Lemmas.Frame
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Handshake.Host.Log
import TcpLayer.Lemmas.Data.Cong
import TcpLayer.Lemmas.Data.Kept
import TcpLayer.Lemmas.Timers.Progress
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Timers.Row.Unsent.SentStatic
/-! # TcpLayerTopTimersRowUnsent: UnsentSentCond and TcpTopRel kept by an unsent row (one module: they share the net notation's match) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4B_UnsentRel
open TcpLayerTopFrame
open TcpLayerTopFrameHost
open TcpLayerTopFrameHostRows
open TcpLayerTopFrameHostDue
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- Remaining per-segment RFC, endpoint-trace, and send-touched frame obligations for
a prepared row dropped at `Layer.unsent` (including `#583` Item 2 `congRec_new_tim` /
`cwndRed_new_tim` inside `SentEndpointObl` and the general `plan_row` -> `SendOk` /
`ChangedRows` / `ChangedNotBefore` / `ChangedDue` bridge). -/
structure UnsentSentCond {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Array U8 32#usize)
    (s' s'' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (init : List (Inc Msg))
    (l es : List (CallsEv Msg)) (now : U64) (at_ : Usize) (row row' : conn.Conn Bf Rn)
    (inc : Inc Msg) (out' : Slice U8) (seg : TcpProtoSpec.Segment) (tos : U8) (hop : Option U8)
    (f : Nr) : Type where
  tx : TcpProtoSpec.Tx
  more : TcpProtoSpec.SendMore
  t_eq : tx.t = (TcpLayerStepClock.effNow s' now).val
  bytes_eq : tx.bytes = ⟪out'.val⟫
  seg_eq : tx.seg = seg
  ect_eq : tx.ect = ((tos.val % 4 == 2) || (tos.val % 4 == 1))
  df_eq : tx.dontFragment = true
  ds_eq : more.diffserv = tos.val / 4
  ttl_eq : ∀ v, hop = some v → v.val = more.ttl
  ports_eq : tx.seg.header.srcPort = UInt16.ofNat row.ends.local_port.val ∧
    tx.seg.header.dstPort = UInt16.ofNat row.ends.remote_port.val
  no_rst : tx.seg.header.flags.rst = false
  send_ok : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    TcpProtoSpec.SendOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto tx
  valid_extra : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    (∀ cap, (tcpLocalConfigOf config.receive_bytes key).maxSndWndCap = some cap →
      (TcpProtoSpec.sndState inc.agreed (inc.proto ++ [.sent tx])).maxWnd ≤ cap ∧
        cap ≤ 65535 * 2 ^ TcpProtoSpec.maxShift) ∧
    (inc.agreed.tsOk = true → (TcpProtoSpec.txs (inc.proto ++ [.sent tx])).any
        (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TcpProtoSpec.TsClockOk (tcpLocalConfigOf config.receive_bytes key).clock 0
        (TcpProtoSpec.bytesSent (inc.proto ++ [.sent tx])) TcpProtoSpec.mslMs) ∧
    (!(TcpProtoSpec.ourSyns (inc.proto ++ [.sent tx])).isEmpty = true →
      TcpProtoSpec.IsnClockOk (tcpLocalConfigOf config.receive_bytes key).isnClock 0 ∧
        TcpProtoSpec.IsnKeyedOk (tcpLocalConfigOf config.receive_bytes)) ∧
    (TcpProtoSpec.bareAck inc.agreed inc.proto tx.seg = true →
      TcpProtoSpec.windowUpdate inc.agreed inc.proto tx.seg = false →
      0 < (TcpProtoSpec.ackAllowance inc.agreed inc.proto).1) ∧
    TcpProtoSpec.AgreedOk net.version (tcpLocalConfigOf config.receive_bytes key).rcvShiftWanted
      (inc.proto ++ [.sent tx]) inc.agreed ∧
    ¬ (TcpProtoSpec.lastAck inc.agreed inc.proto = true ∧
        TcpProtoSpec.ourFinAcked inc.agreed inc.proto = true) ∧
    ¬ (TcpProtoSpec.timeWait inc.agreed inc.proto = true ∧
        TcpProtoSpec.twAnchor inc.agreed inc.proto + 2 * TcpProtoSpec.mslMs ≤ tx.t)
  sent_obl : ∀ net, TcpProtoSpec.HostForm.network inc.pair = some net →
    TcpLayerTopTimersSendEndpoint.SentEndpointObl net (tcpLocalConfigOf config.receive_bytes key)
      tcpEndpointConfig inc.agreed (TcpProtoSpec.entries inc.log) tx more inc.start.isReopened
  timestamp_ok : tx.seg.isSynAck = true →
    (TcpProtoSpec.ourSyns inc.proto).any (·.isInitialSyn) = false →
    ∀ syn, TcpProtoSpec.peerInitialSyn inc.proto = some syn →
      (!tx.seg.tsValues.isEmpty) =
        (match (TcpProtoSpec.txs inc.proto).find? (fun tx0 => tx0.seg.isSynAck) with
        | some first => !first.seg.tsValues.isEmpty
        | none => TcpProtoSpec.passiveSynOffer inc.agreed (TcpProtoSpec.entries inc.log)
            inc.start.isReopened && !syn.tsValues.isEmpty)
  reopen_ok : TcpProtoSpec.HostForm.IncReopens (tcpLocalConfigOf config.receive_bytes) key 0
    (init ++ [TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]])
  changed_rows :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedRows mem laws config key s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  changed_nb :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedNotBefore mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  changed_due :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    let cs' := fun n => if n = slotRecordId at_ row then init ++ [inc2] else cs n
    ChangedDue mem laws s'' cs' (l ++ es ++ [ev]) at_ row' inc2
  ack_deadlines_live :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair tx more (tcpIpRefusalOf f)
    let inc2 := TcpLayerTopFrame.Inc.appendOwn inc [.entry (.sent tx more)]
    AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
    ∀ idx r, inc2.proto[idx]? = some (.received r) →
      TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) r = true →
      r.t + TcpProtoSpec.ackDelayMs ≤ s''.clock.val →
      (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
        tx0.t < r.t + TcpProtoSpec.ackDelayMs ∧
        TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
      TcpProtoSpec.HostCalls.AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r

private theorem unsent_on_time {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    (now : U64) (at_ : Usize) {row row' : conn.Conn Bf Rn}
    {cs cs' : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    {ev : CallsEv Msg} {tq : Nat}
    (hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val)
    (hclk_eq_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now =
      (TcpLayerStepClock.effNow s' now).val)
    (hclk'' : s''.clock = TcpLayerStepClock.effNow s' now)
    (hci' : ClockInv mem laws config.receive_bytes key s' (l ++ es))
    (hreads' : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es)) cs)
    (hRows' : RowsInv mem laws config key s' cs (l ++ es))
    (hci2 : ClockInv mem laws config.receive_bytes key s'' (l ++ es ++ [ev]))
    (hq2 : HostQueueInv mem laws s'' (l ++ es ++ [ev]))
    (hreads2 : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es ++ [ev])) cs')
    (hRows2 : RowsInv mem laws config key s'' cs' (l ++ es ++ [ev]))
    (hslot_step : TcpLayerTopFrameHost.SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] tq at_ row row' init inc inc2)
    (hslot' : SlotSome mem s'' at_ row')
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (hmatch2_ex : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es ++ [ev]) (slotRecordId at_ row) row' inc2)
    (hrow'_gen : row'.generation = row.generation)
    (hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state)
    (hlive : HasFourTuple row.state)
    (hack_dl : TcpProtoSpec.HostCalls.AckDeadlinesOkCalls (l ++ es ++ [ev]) (slotRecordId at_ row) inc2.agreed inc2.proto ∧
      ∀ idx r, inc2.proto[idx]? = some (.received r) →
        TcpProtoSpec.needsAck inc2.agreed (inc2.proto.take idx) r = true →
        r.t + TcpProtoSpec.ackDelayMs ≤ s''.clock.val →
        (∃ k tx0, idx < k ∧ k < inc2.proto.length ∧ inc2.proto[k]? = some (.sent tx0) ∧
          tx0.t < r.t + TcpProtoSpec.ackDelayMs ∧
          TcpProtoSpec.acksRx inc2.agreed (inc2.proto.take idx) r tx0 = true) ∨
        TcpProtoSpec.HostCalls.AckDeferredBelow (l ++ es ++ [ev]) (slotRecordId at_ row) r)
    (hicmp2 : TcpProtoSpec.HostCalls.UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (l ++ es ++ [ev])) :
    OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
  intro hrec
  have hlat2 : (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [ev]) =
      (tcpHostForm config.receive_bytes key).clock (l ++ es) now := by
    rw [← hci2.clock_eq, hclk'', hclk_eq_form]
  have hsub : ∀ z ∈ l ++ es, z ∈ l ++ es ++ [ev] := fun _ hz => List.mem_append_left _ hz
  refine TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step hrec hci' hreads' hRows' hci2 hq2 hreads2 hRows2
    hsub (by rw [← hci'.clock_eq, hclk_eq_form]; exact hclk_le) (by rw [hlat2]) ?_ ?_ hicmp2
  · intro i r0 inc0 hact_i
    rcases TcpLayerTopFrameHost.active_after hslot_step hRows' i r0 inc0 hact_i with
      ⟨hi_eq, hr0_eq, rfl⟩ | ⟨hne_i, hact0⟩
    · right
      have hsid : slotRecordId i r0 = slotRecordId at_ row := by
        rw [hi_eq, hr0_eq]; unfold slotRecordId; rw [hrow'_gen]
      rw [hsid]
      refine ⟨hack_dl.1, fun idx r hidx hneeds hdue => ?_⟩
      rw [hclk_eq_form, ← hclk''] at hdue
      exact hack_dl.2 idx r hidx hneeds hdue
    · left
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) :=
        hslot_step.cs'_other _ (TcpLayerTopFrameHost.other_id_ne i r0 hne_i)
      exact ⟨hcs_eq, hact0.2.2.2.in_names⟩
  · intro nm0 hnm0 inc0 hinc0 hn_act
    have hnm_l : nm0 ∈ names (toHostLog (l ++ es)) :=
      (TcpLayerTopFrameHost.names_after hslot_step nm0).mp hnm0
    rcases TcpLayerTopFrameHost.mem_cs' hslot_step hinc0 with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩ | ⟨hne_nm, hold⟩
    · left
      have hno_l : ¬ ActiveRowOwns mem laws s' (l ++ es) (slotRecordId at_ row) inc0 := by
        rintro ⟨_, _, _, _, _, hm0⟩
        have hlk := (hreads'.1 _ hmatch0.in_names).2.1
        rw [hcs_nm] at hlk
        have hend := TcpLayerTopDataRelOnTime.linked_init_ended hlk inc0 hp
        rw [hm0.not_ended] at hend; cases hend
      exact ⟨hnm_l, TcpLayerTopFrameHost.mem_init hslot_step hp, hno_l⟩
    · exfalso
      apply hn_act
      have hft' : HasFourTuple row'.state := hrow'_ft.mpr hlive
      have hne' : row'.state ≠ .Closed := fun hc => by simp [HasFourTuple, hc] at hft'
      have hrec_id : slotRecordId at_ row' = slotRecordId at_ row := by
        unfold slotRecordId; rw [hrow'_gen]
      exact ⟨at_, row', hslot', hne', hrec_id, hmatch2_ex⟩
    · left
      have hno_l : ¬ ActiveRowOwns mem laws s' (l ++ es) nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        rcases TcpLayerTopFrameHost.slot_before hslot_step i r0 hs with ⟨rfl, rfl⟩ | ⟨hi, hs'⟩
        · exact hne_nm hnm_i.symm
        · subst hnm_i
          exact hn_act ⟨i, r0, hs', hne0, rfl,
            TcpLayerTopFrameHost.match_other hslot_step i r0 inc0 hi hm0⟩
      exact ⟨hnm_l, hold, hno_l⟩

private theorem unsent_sent_endpoint {Message Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (inc : Inc Message) (tx : Tx) (more : SendMore)
    (endpoint : EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (noPending : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (entryTime : ∀ entry ∈ entries inc.log, entry.time ≤ tx.t)
    (noReset : tx.seg.header.flags.rst = false)
    (notEnded : ended inc.proto = false) (noAbort : (entries inc.log).any Entry.abortCall = false)
    (valid : ValidTraceUntimed cfgOf secret net 0 inc.agreed
      (proj (entries inc.log ++ [.sent tx more])))
    (sent : TcpLayerTopTimersSendEndpoint.SentEndpointObl net (cfgOf secret)
      tcpEndpointConfig inc.agreed (entries inc.log) tx more inc.start.isReopened)
    (timestamp : tx.seg.isSynAck = true → (ourSyns inc.proto).any (·.isInitialSyn) = false →
      ∀ syn, peerInitialSyn inc.proto = some syn →
        (!tx.seg.tsValues.isEmpty) =
          (match (txs inc.proto).find? (fun first => first.seg.isSynAck) with
          | some first => !first.seg.tsValues.isEmpty
          | none => passiveSynOffer inc.agreed (entries inc.log) inc.start.isReopened &&
              !syn.tsValues.isEmpty))
    (opened : tx.seg.isInitialSyn = true → openedActively (entries inc.log) = true) :
    EndpointTraceUntimed cfgOf secret net 0 tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.sent tx more]) inc.start.isReopened ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.sent tx more]) inc.start.isReopened := by
  exact TcpLayerTopTimersSendEndpoint.endpointTraceUntimed_and_noPending_snoc_sent
    cfgOf secret net 0 tcpEndpointConfig inc.agreed (entries inc.log) inc.start.isReopened
    tx more endpoint noPending entryTime (fun h => by rw [noReset] at h; cases h)
    notEnded noAbort valid sent
    (fun hsyn hpassive => timestamp hsyn (by
      change (ourSyns (proj (entries inc.log))).any (·.isInitialSyn) = false
      simpa using hpassive)) opened

private theorem ecn_hold_clock_after_sent {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row after : conn.Conn B E} {built : output.Built} {beforeClock now : U64}
    (hsent : output.Conn.sent iR iM eR eM row built now = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (fourBefore : HasFourTuple row.state)
    (lower : 1000 ≤ row.rtt.rto.val) (cap : row.rtt.rto.val ≤ 60000)
    (prior : EcnHoldClock row beforeClock) (clockMono : beforeClock.val ≤ now.val) :
    EcnHoldClock after now := by
  intro _ live held far
  have liveBefore : row.state ≠ .TimeWait := by
    intro waiting
    change row.incarnation.state = .TimeWait at waiting
    rcases hcore.state_step with same | ⟨transition, _⟩ | ⟨transition, _⟩ | ⟨transition, _⟩
    · exact live (same.trans waiting)
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
    · rw [waiting] at transition; cases transition
  obtain ⟨_, _, timer, _, _⟩ := TcpLayerTopTimersBurstSent.sent_retransmit_timer
    _ _ _ _ now row after built lower hsent
  rcases timer with retained | allocated
  · exact (prior fourBefore liveBefore
      (hcore.ecn_hold_eq.symm.trans held) (retained.symm.trans far)).trans clockMono
  · change after.timers.retransmit.val = min (now.val + min row.rtt.rto.val seq.FAR.val)
      U64.max at allocated
    rw [far] at allocated
    apply rto_clock_near_max cap
    omega

private theorem unsent_row_hold_clocks {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} {l : List (CallsEv Msg)}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {now : U64} {row after row' : conn.Conn Bf Rn}
    (hslot : SlotSome mem s' at_ row) (hslot' : SlotSome mem s'' at_ row')
    (four : HasFourTuple row.state) (lower : 1000 ≤ row.rtt.rto.val)
    (hRows' : RowsInv mem laws config key s' cs l)
    (hci' : ClockInv mem laws config.receive_bytes key s' l)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent (planOccupies s'.built.plan) after)
    (hs_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val) :
    ∀ j rj, SlotSome mem s'' j rj → EcnHoldClock rj (TcpLayerStepClock.effNow s' now) := by
  intro j rj hsj
  by_cases hje : j = at_
  · subst j
    obtain ⟨_, _, _, hsj_row⟩ := hsj
    obtain ⟨_, _, _, hslot'_row⟩ := hslot'
    rw [hslot'_row] at hsj_row
    obtain rfl := Option.some.inj (ok_inj hsj_row)
    rw [hrow'_eq]
    change EcnHoldClock after (TcpLayerStepClock.effNow s' now)
    have hwf := (hRows'.slot_wf at_ row hslot).connected four
    have cap := hwf.rto_max
    exact ecn_hold_clock_after_sent hsent hcore four lower cap
      (hci'.row_ecn_hold_clock at_ row hslot) hclk_le
  · have hsj' : SlotSome mem s' j rj := by
      obtain ⟨c, hc, hb, hr⟩ := hsj
      exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
    exact (hci'.row_ecn_hold_clock j rj hsj').clock_mono hclk_le

private theorem unsent_row_fresh_isn {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize} {l : List (CallsEv Msg)}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {now : U64} {row after row' : conn.Conn Bf Rn}
    (hslot : SlotSome mem s' at_ row) (hslot' : SlotSome mem s'' at_ row')
    (four : HasFourTuple row.state) (_lower : 1000 ≤ row.rtt.rto.val)
    (hRows' : RowsInv mem laws config key s' cs l)
    (hci' : ClockInv mem laws config.receive_bytes key s' l)
    (hsent : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent (planOccupies s'.built.plan) after)
    (hs_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val) :
    ∀ j rj, SlotSome mem s'' j rj → FreshIsnClock key rj (TcpLayerStepClock.effNow s' now) := by
  intro j rj hsj
  by_cases hje : j = at_
  · subst j
    obtain ⟨_, _, _, hsj_row⟩ := hsj
    obtain ⟨_, _, _, hslot'_row⟩ := hslot'
    rw [hslot'_row] at hsj_row
    obtain rfl := Option.some.inj (ok_inj hsj_row)
    rw [hrow'_eq]
    obtain ⟨_, cursor⟩ := TcpLayerTopTimersBurstSent.sent_cursor _ _ _ _ _ row after s'.built hsent
    have issMax : row.incarnation.send.iss.val ≤ row.incarnation.send.max.val := by
      have a := ((hRows'.slot_wf at_ row hslot).connected four).iss_le_una
      have b := ((hRows'.slot_wf at_ row hslot).connected four).una_le_next
      have c := ((hRows'.slot_wf at_ row hslot).connected four).next_le_max
      change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at a
      change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at b
      change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at c
      omega
    have maxLe : row.incarnation.send.max.val ≤ (unsentAfterSent (planOccupies s'.built.plan) after).incarnation.send.max.val := by
      change row.incarnation.send.max.val ≤ after.incarnation.send.max.val
      rw [cursor.max_val]; exact Nat.le_max_right _ _
    exact TcpLayerTopTimersRowEmit.SentCorePreserved.freshIsnClock
      (show TcpLayerTopTimersRowEmit.SentCorePreserved row (unsentAfterSent (planOccupies s'.built.plan) after) from
        hcore.trans { TcpLayerTopTimersRowEmit.SentCorePreserved.refl after with }) maxLe issMax
      (hci'.row_fresh_isn at_ row hslot) hclk_le
  · have hsj' : SlotSome mem s' j rj := by
      obtain ⟨c, hc, hb, hr⟩ := hsj
      exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
    exact (hci'.row_fresh_isn j rj hsj').clock_mono hclk_le

theorem unsent_row_rel_of_cond {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s' s'' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) {row after row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
    {init : List (Inc Msg)} {inc : Inc Msg} {out' : Slice U8} {seg : TcpProtoSpec.Segment}
    {tos : U8} {hop : Option U8} {f : Nr}
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hreads' : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es)) cs)
    (hRows' : RowsInv mem laws config key s' cs (l ++ es))
    (hNB' : NotBeforeInv mem laws s' cs (l ++ es))
    (hDue' : DueInv mem laws s' cs (l ++ es))
    (hslot : SlotSome mem s' at_ row)
    (hready : TcpLayerTopTimersBurstHost.PreparedRowReady
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len)
    (hrq : send_of_with row.ends.network hd.len tos hop = ok hd.requested)
    (hout'_len : out'.length = hd.len.val)
    (hsent : output.Conn.sent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after)
    (hcore : TcpLayerTopTimersRowEmit.SentCorePreserved row after)
    (hrow'_eq : row' = unsentAfterSent (planOccupies s'.built.plan) after)
    (hslot' : SlotSome mem s'' at_ row')
    (hclk'' : s''.clock = TcpLayerStepClock.effNow s' now)
    (hs_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j)
    (hs_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows)
    (hs_ow : s''.owed = s'.owed) (hs_os : s''.owed_start = s'.owed_start)
    (hs_ol : s''.owed_len = s'.owed_len) (hs_dm : s''.deferred_mask = s'.deferred_mask)
    (hs_da : s''.deferred_at = s'.deferred_at) (hs_ro : s''.reports_owed = s'.reports_owed)
    (hs_ao : s''.advice_owed = s'.advice_owed)
    (hs_turn : ∀ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s''.rows = ok n → 0 < n.val → s''.turn.val < n.val)
    (hs_key : s''.key = s'.key)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc)
    (hcond : UnsentSentCond mem laws config key s' s'' cs init l es now at_ row row' inc out' seg tos hop f) :
    let ev : CallsEv Msg := CallsEv.unsentSeg (slotRecordId at_ row) inc.pair hcond.tx hcond.more (tcpIpRefusalOf f)
    TcpTopRel mem laws config key s'' (l ++ es ++ [ev]) (h ++ [.down (.request hd.requested), .unsent f]) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) := by
  let nm := slotRecordId at_ row
  let ev : CallsEv Msg := CallsEv.unsentSeg nm inc.pair hcond.tx hcond.more (tcpIpRefusalOf f)
  let x_tag : TcpProtoSpec.HostForm.Tagged Msg := ⟨some inc.pair, none, .entry (.sent hcond.tx hcond.more)⟩
  let inc2 : Inc Msg := Inc.appendOwn inc [.entry (.sent hcond.tx hcond.more)]
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then init ++ [inc2] else cs n
  have hstatic := sent_static_frame _ _ _ _ row after s'.built (TcpLayerStepClock.effNow s' now) hsent
  have hrow'_gen : row'.generation = row.generation := by rw [hrow'_eq]; exact hstatic.1
  have hrow'_ends : row'.incarnation.ends = row.incarnation.ends := by rw [hrow'_eq]; exact hstatic.2.1
  have hrow'_bound : row'.bound = row.bound := by rw [hrow'_eq]; exact hstatic.2.2.1
  have hrow'_reports : row'.reports = row.reports := by rw [hrow'_eq]; exact hstatic.2.2.2.1
  have hrow'_reset : row'.reset = row.reset := by rw [hrow'_eq]; exact hstatic.2.2.2.2.1
  have hrow'_now : row'.now = row.now := by rw [hrow'_eq]; exact hstatic.2.2.2.2.2.1
  have hrow'_neg : row'.incarnation.retrans.negative_advice_owed = row.incarnation.retrans.negative_advice_owed := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.1
  have hrow'_cm : (row'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.1
  have hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.1
  have hrow'_cl : row'.incarnation.state = .Closed ↔ row.incarnation.state = .Closed := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.2.1
  have hrow'_li : row'.incarnation.state = .Listen ↔ row.incarnation.state = .Listen := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.2.2
  have hci' := hRel'.clock_inv
  have hq' := hRel'.host_queue
  have hclk_le : s'.clock.val ≤ (TcpLayerStepClock.effNow s' now).val := by
    rw [TcpLayerStepClock.effNow_val]; exact le_max_right _ _
  have hclk_eq_form : (tcpHostForm config.receive_bytes key).clock (l ++ es) now =
      (TcpLayerStepClock.effNow s' now).val := by
    rw [← TcpLayerTopTimersReset.effNow_eq_clock now hci']
  have heff_val : (TcpLayerStepClock.effNow s' now).val = max (callTime now) s'.clock.val :=
    TcpLayerStepClock.effNow_val s' now
  have hnd : NonDecreasing (l ++ es ++ [ev]) :=
    nonDecreasing_append_singleton hci'.non_decreasing
      (fun e he ta hta => le_trans (calls_time_le_clock hci' e he ta hta) hclk_le)
      (by simp only [ev, CallsEv.time, hcond.t_eq])
  have hinc_entries : TcpProtoSpec.entries inc2.log = TcpProtoSpec.entries inc.log ++ [.sent hcond.tx hcond.more] := by
    change TcpProtoSpec.entries (inc.carried ++ (inc.own ++ [Ev.entry (.sent hcond.tx hcond.more)])) = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_append]
    rfl
  have hinc_proto : inc2.proto = inc.proto ++ [.sent hcond.tx] := by
    change TcpProtoSpec.proj (TcpProtoSpec.entries inc2.log) = _
    rw [hinc_entries, TcpProtoSpec.proj, List.filterMap_append]
    rfl
  have hnet_ex : ∃ net, TcpProtoSpec.HostForm.network inc.pair = some net := by
    obtain ⟨hrecs, -⟩ := hreads'
    obtain ⟨_, _, _, _, _, _, _, _, hok⟩ := hrecs nm hmatch0.in_names
    obtain ⟨net, hnet, _⟩ := hok inc (by rw [hcs_nm]; simp)
    exact ⟨net, hnet⟩
  obtain ⟨net, hnet⟩ := hnet_ex
  have hinc_ok_old : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    obtain ⟨hrecs, -⟩ := hreads'
    exact (hrecs nm hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
  obtain ⟨net0, hnet0, hown0, hendp0⟩ := hinc_ok_old
  rw [hnet] at hnet0; obtain rfl := Option.some.inj hnet0
  have hno0 := hmatch0.no_pending_obl
  have hvalid0 : TcpProtoSpec.ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed inc.proto :=
    hendp0.2.2.2.2.1
  have hports0 : ∀ y ∈ inc.proto.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none),
      y = (hcond.tx.seg.header.srcPort, hcond.tx.seg.header.dstPort) := by
    intro y hy
    have hpair_eq := hmatch0.pair_eq hready.live
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hreads' hmatch0.in_names
      inc (by rw [hcs_nm]; simp)
    obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hy
    obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
    have hports_tx : (inc.pair.localSocket.port, inc.pair.remoteSocket.port) =
        (hcond.tx.seg.header.srcPort, hcond.tx.seg.header.dstPort) := by
      have hpe : (inc.pair.localSocket.port, inc.pair.remoteSocket.port) =
          (UInt16.ofNat row.ends.local_port.val, UInt16.ofNat row.ends.remote_port.val) := by
        rw [← hpair_eq]; rfl
      rw [hpe, hcond.ports_eq.1, hcond.ports_eq.2]
    cases en with
    | sent s0 n0 =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.1 s0 n0 hen
      rw [← hfe, h1.1, h1.2.1, hports_tx]
    | received r0 m0 =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      simp only [Option.some.injEq] at hfe
      have h1 := hp_mem.2 r0 m0 hen
      rw [← hfe, h1.1, h1.2.1, hports_tx]
    | wire w =>
      simp [TcpProtoSpec.Entry.event?] at hev; subst hev
      have hsh := hendp0.1 (.wire w) hen
      cases w <;> simp at hsh hfe
    | user _ uc =>
      cases uc <;> simp [TcpProtoSpec.Entry.event?] at hev
      subst hev; simp at hfe
    | _ => simp [TcpProtoSpec.Entry.event?] at hev
  have ht_proto : ∀ ev0 ∈ inc.proto, ev0.time ≤ hcond.tx.t := by
    intro ev0 hev0
    have h1 := TcpProtoSpec.HostCalls.Uniq.proto_event_time_le hreads'
      (fun e he ta hta => le_trans (hci'.host_time_le e he ta hta) hclk_le)
      hmatch0.in_names (by rw [hcs_nm]; simp) hev0
    rw [hcond.t_eq]; exact h1
  have ht_entries : ∀ y ∈ TcpProtoSpec.entries inc.log, y.time ≤ hcond.tx.t := by
    intro y hy
    have h1 := TcpLayerTopRecoverable.entries_time_le_of_hostReads hreads'
      (fun e he ta hta => le_trans (hci'.host_time_le e he ta hta) hclk_le)
      hmatch0.in_names inc (by rw [hcs_nm]; simp) y hy
    rw [hcond.t_eq]; exact h1
  have hv_extra := hcond.valid_extra net hnet
  have hvalid2 : TcpProtoSpec.ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      inc2.agreed inc2.proto := by
    rw [hinc_proto]
    exact TcpLayerTopTimersSendRfc.validTraceUntimed_snoc_sent (tcpLocalConfigOf config.receive_bytes)
      key net 0 inc.agreed inc.proto hcond.tx hvalid0 hports0 hv_extra.1 ht_proto
      hv_extra.2.1 hv_extra.2.2.1 hv_extra.2.2.2.1 hv_extra.2.2.2.2.1
      hmatch0.not_ended hmatch0.not_pending_abort hv_extra.2.2.2.2.2.1 hv_extra.2.2.2.2.2.2
      (hcond.send_ok net hnet)
  have hvalid_entries : TcpProtoSpec.ValidTraceUntimed
      (tcpLocalConfigOf config.receive_bytes) key net 0 inc.agreed
      (proj (entries inc.log ++ [.sent hcond.tx hcond.more])) := by
    rw [← hinc_entries]
    exact hvalid2
  have hendp2 : TcpProtoSpec.EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0
      tcpEndpointConfig inc2.agreed (TcpProtoSpec.entries inc2.log) inc2.start.isReopened ∧
      TcpProtoSpec.NoPendingEndpointObligations tcpEndpointConfig inc2.agreed
        (TcpProtoSpec.entries inc2.log) inc2.start.isReopened := by as_aux_lemma =>
    have hag : inc2.agreed = inc.agreed := rfl
    have hstart : inc2.start = inc.start := rfl
    rw [hinc_entries, hag, hstart]
    exact unsent_sent_endpoint (tcpLocalConfigOf config.receive_bytes) key net inc hcond.tx hcond.more
      hendp0 hno0 ht_entries hcond.no_rst hmatch0.not_ended hmatch0.no_abort_call
      hvalid_entries (hcond.sent_obl net hnet) hcond.timestamp_ok
      (by
        have read := hreads'.1 nm hmatch0.in_names
        rw [hcs_nm] at read
        exact TcpLayerTopTimersRowEmit.openedActively_of_initial_send hmatch0 hready.live read
          (show (init ++ [inc])[init.length]? = some inc by simp) hvalid_entries)
  have hok2 : inc2.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net, hnet, fun e he => ?_, hendp2.1⟩
    simp only [inc2, Inc.appendOwn, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hown0 e he
    · trivial
  have htag2 : TcpProtoSpec.HostForm.TagOk inc.pair x_tag := by
    refine ⟨fun q hq => by simp [x_tag] at hq; exact hq.symm, fun _ => rfl, ⟨?_, ?_⟩⟩
    · intro lp rp la he0
      simp only [x_tag, Ev.ends, Option.some.injEq, Prod.mk.injEq] at he0
      obtain ⟨rfl, rfl, rfl⟩ := he0
      have hpair_eq := hmatch0.pair_eq hready.live
      have hnet_loc : net.localAddress = inc.pair.localSocket.address := by
        unfold TcpProtoSpec.HostForm.network at hnet
        cases h1 : inc.pair.localSocket.address <;> cases h2 : inc.pair.remoteSocket.address <;>
          simp [h1, h2] at hnet
        all_goals (cases hnet; rfl)
      refine ⟨?_, ?_, ?_⟩
      · rw [hcond.ports_eq.1, ← hpair_eq]; rfl
      · rw [hcond.ports_eq.2, ← hpair_eq]; rfl
      · rw [(hcond.sent_obl net hnet).open_local_addr, hnet_loc]
    · simp [x_tag, Ev.openCall, OpensOk]
  have hev_log : toHostLog [ev] = [.conn nm x_tag] := rfl
  have hrow'_ft : HasFourTuple row'.incarnation.state ↔ HasFourTuple row.incarnation.state := by
    rw [hrow'_eq]; exact hstatic.2.2.2.2.2.2.2.2.1
  have hmatch2_ex : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es ++ [ev]) nm row' inc2 := by
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft2⟩ := hcond.changed_rows.slot_wf
    obtain ⟨inc_w, hgl_w, hm_w, _⟩ :=
      (hft2 (hrow'_ft.mpr hready.live)).matched
    have hrec_id : slotRecordId at_ row' = nm := by unfold slotRecordId; rw [hrow'_gen]; rfl
    rw [hrec_id] at hgl_w hm_w
    have hinc_eq : inc_w = inc2 := by
      have : (cs' nm).getLast? = some inc2 := by simp [cs']
      rw [this] at hgl_w; exact (Option.some.inj hgl_w).symm
    exact hinc_eq ▸ hm_w
  have hreads2 : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog (l ++ es ++ [ev])) cs' := by
    rw [toHostLog_append, hev_log]
    refine TcpLayerTopHandshakeHostLog.hostReads_snoc_existing_conn hreads' nm x_tag init inc
      hmatch0.in_names hcs_nm ?_ hcond.reopen_ok htag2 hok2 trivial
      (fun _ _ h => by cases h)
      (fun a ha ta tb hta htb => by
        simp only [x_tag, Ev.time, Entry.time, Option.some.injEq] at htb
        rw [← htb, hcond.t_eq]
        exact le_trans (hci'.host_time_le a ha ta hta) hclk_le)
      ?_ (fun _ _ _ _ _ h => by cases h)
    · intro hend
      rw [show ({ inc with own := inc.own ++ [x_tag.ev] } : Inc Msg) = inc2 from rfl] at hend
      exact absurd hend (by rw [hmatch2_ex.not_ended]; decide)
    · intro nm' p hne_nm hp
      have hfl := (hreads'.1 nm hmatch0.in_names).2.2.2.2.2.1
      rw [hcs_nm] at hfl
      have hlen_sub : (subLog nm (toHostLog (l ++ es))).length =
          TcpLayerTopRecoverable.total init + inc.own.length := by
        have h1 := congrArg List.length hfl
        rw [List.length_map] at h1
        rw [h1]; simp [TcpLayerTopRecoverable.total]
      have hcur2 := TcpLayerTopRecoverable.current_last inc2 init
      have hlen2 : TcpLayerTopRecoverable.total init + inc2.own.length =
          (subLog nm (toHostLog (l ++ es))).length + 1 := by
        simp only [inc2, Inc.appendOwn, List.length_append, List.length_singleton]
        omega
      rw [hlen2] at hcur2
      have hp_eq : p = inc.pair := by
        rw [show ({ inc with own := inc.own ++ [x_tag.ev] } : Inc Msg) = inc2 from rfl] at hp
        unfold TcpProtoSpec.HostForm.stateOf at hp
        rw [hcur2] at hp
        dsimp only at hp
        split at hp
        · cases hp
        · split at hp
          · split at hp
            · split at hp <;> cases hp
            · split at hp
              · simp only [List.mem_singleton] at hp; exact hp
              · cases hp
          · simp only [List.mem_singleton] at hp; exact hp
      subst hp_eq
      have hcur1 := TcpLayerTopRecoverable.current_last inc init
      rw [← hlen_sub] at hcur1
      have hmem_old : inc.pair ∈ (TcpProtoSpec.HostForm.recordAt cs (toHostLog (l ++ es)) nm).tcbs := by
        unfold TcpProtoSpec.HostForm.recordAt TcpProtoSpec.HostForm.stateOf
        rw [hcs_nm, hcur1]
        dsimp only
        have hend0 := hmatch0.not_ended
        change TcpProtoSpec.ended (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = false at hend0
        rw [hend0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hph : TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = .start
        · rw [hph]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hft0 := hready.live
          have hss : row.state = .SynSent := by
            have hpeq := hmatch0.phase_eq
            change TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) = rowPhase row at hpeq
            rw [hph] at hpeq
            cases hrs : row.state <;> simp [rowPhase, hrs, HasFourTuple] at hpeq hft0
            · rfl
          have hlive0 := hmatch0.live_sync hft0
          have hnlis : TcpProtoSpec.HostForm.listens (inc.carried ++ inc.own) = false := hlive0.2 hss
          have hact0 : TcpProtoSpec.HostForm.activeOpen (inc.carried ++ inc.own) = true := by
            change TcpProtoSpec.HostForm.activeOpen inc.log = true
            have hcl := hlive0.1
            have hc_ph : TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries inc.log)) = .start := hph
            simp only [TcpProtoSpec.connectionLive, hc_ph, bne_self_eq_false, Bool.and_false, Bool.or_false] at hcl
            have hany : (TcpProtoSpec.entries inc.log).any TcpProtoSpec.Entry.openCall = true :=
              (Bool.and_eq_true _ _ |>.mp hcl).1
            have hnl : TcpProtoSpec.HostForm.listens inc.log = false := hnlis
            unfold TcpProtoSpec.HostForm.activeOpen
            unfold TcpProtoSpec.HostForm.listens at hnl
            generalize TcpProtoSpec.entries inc.log = tr at hany hnl ⊢
            unfold TcpProtoSpec.lastCall at hnl ⊢
            induction tr using List.reverseRecOn with
            | nil => simp at hany
            | append_singleton tr e ih =>
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
                List.filterMap_cons] at hnl ⊢
              cases e with
              | user t c =>
                cases c with
                | openActive la rb rt => rfl
                | openPassive la => simp at hnl
                | _ =>
                  simp only [List.any_append, List.any_cons, List.any_nil,
                    TcpProtoSpec.Entry.openCall, Bool.or_false] at hany
                  exact ih hany hnl
              | _ =>
                simp only [List.any_append, List.any_cons, List.any_nil,
                  TcpProtoSpec.Entry.openCall, Bool.or_false] at hany
                exact ih hany hnl
          rw [hnlis, hact0]
          simp
        · have hbeq : (TcpProtoSpec.phase inc.agreed (TcpProtoSpec.proj (TcpProtoSpec.entries (inc.carried ++ inc.own))) == .start) = false :=
            beq_false_of_ne hph
          rw [hbeq]
          simp
      have huniq_old := hreads'.2.2.2.1 (toHostLog (l ++ es)).length nm nm' inc.pair (Ne.symm hne_nm)
      rw [List.take_length] at huniq_old
      exact huniq_old hmem_old
  have hci2 : ClockInv mem laws config.receive_bytes key s'' (l ++ es ++ [ev]) := by as_aux_lemma =>
    have hclock_eq2 : s''.clock.val = (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [ev]) := by
      have hlat : (tcpHostForm config.receive_bytes key).latest (l ++ es ++ [ev]) =
          (TcpLayerStepClock.effNow s' now).val := by
        rw [TcpLayerTopTimersReset.latest_append,
          TcpLayerTopTimersReset.latest_singleton _ _ hcond.tx.t (by simp [tcpHostForm, TcpProtoSpec.HostCalls.form, ev, CallsEv.time]),
          hcond.t_eq, ← hci'.clock_eq]
        exact Nat.max_eq_right hclk_le
      rw [hclk'', hlat]
    refine hci'.frame [.log, .clock, .turn, .rows] ?_ ?_
    · clock_same
      case clockLe => rw [hclk'']; exact hclk_le
    · clock_rest
      case clock_lt_far => rw [hclk'']; exact TcpLayerStepClock.effNow_lt_far s' now hci'.clock_lt_far
      case non_decreasing => exact hnd
      case clock_eq => exact hclock_eq2
      case turn_bound => exact hs_turn
      case host_time_le =>
        intro e he ta hta
        rw [toHostLog_append, hev_log, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact le_trans (hci'.host_time_le e he ta hta) (by rw [hclk'']; exact hclk_le)
        · simp only [x_tag, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
          rw [← hta, hcond.t_eq, hclk'']
      case row_now_le =>
        intro j rj hsj
        by_cases hje : j = at_
        · subst j
          obtain ⟨_, _, _, hsj_row⟩ := hsj
          obtain ⟨_, _, _, hslot'_row⟩ := hslot'
          rw [hslot'_row] at hsj_row
          obtain rfl := Option.some.inj (ok_inj hsj_row)
          rw [hrow'_now, hclk'']
          exact le_trans (hci'.row_now_le at_ row hslot) hclk_le
        · have hsj' : SlotSome mem s' j rj := by
            obtain ⟨c, hc, hb, hr⟩ := hsj
            exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hje).symm.trans hr⟩
          rw [hclk'']
          exact le_trans (hci'.row_now_le j rj hsj') hclk_le
      case row_ecn_hold_clock =>
        rw [hclk'']
        exact unsent_row_hold_clocks hslot hslot' hready.live hready.rto_ge hRows' hci'
          hsent hcore hrow'_eq hs_cnt hs_other hclk_le
      case row_fresh_isn =>
        rw [hclk'']
        exact unsent_row_fresh_isn hslot hslot' hready.live hready.rto_ge hRows' hci'
          hsent hcore hrow'_eq hs_cnt hs_other hclk_le
  have hslot_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, hr⟩ := hslot; exact hr
  have hslot'_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s''.rows at_ = ok (some row') := by
    obtain ⟨_, _, _, hr⟩ := hslot'; exact hr
  have hslot_step : SlotStep mem laws s' s'' cs cs' (l ++ es) [ev] hcond.tx.t at_ row row' init inc inc2 := by
    refine ⟨hslot, hslot'_row, hs_cnt, hs_other, hrow'_gen, hcs_nm, by simp [cs', nm],
      fun n hn => by simp [cs', show n ≠ nm from hn], rfl, rfl, rfl, rfl,
      hmatch0, ?_, by rw [hclk'']; exact hclk_le, fun h => by rw [hs_ro]; exact h⟩
    · intro h0 hmem0
      rw [hev_log, List.mem_singleton] at hmem0
      subst hmem0
      exact ⟨x_tag, rfl, rfl, rfl⟩
  have hchanged_pairs : ChangedPairs mem s'' at_ row' := by
    refine ⟨fun j r2 hne hsj hft_r hft2 => ?_, fun j r2 hne hsj hl1 hl2 => ?_, fun i r1 hne hsi hl1 hl2 => ?_⟩
    · change row'.incarnation.ends ≠ r2.ends
      rw [hrow'_ends]
      have hsj' : SlotSome mem s' j r2 := by
        obtain ⟨c, hc, hb, hr⟩ := hsj
        exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne.symm).symm.trans hr⟩
      exact hRows'.unique_tcb at_ j row r2 hne hslot hsj' hready.live hft2
    · rw [hrow'_bound]; change row'.incarnation.ends.local_port = r2.ends.local_port → _
      rw [hrow'_ends]
      have hsj' : SlotSome mem s' j r2 := by
        obtain ⟨c, hc, hb, hr⟩ := hsj
        exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne.symm).symm.trans hr⟩
      exact hRows'.unique_listen at_ j row r2 hne hslot hsj' (hrow'_li.mp hl1) hl2
    · rw [hrow'_bound]; change r1.ends.local_port = row'.incarnation.ends.local_port → _
      rw [hrow'_ends]
      have hsi' : SlotSome mem s' i r1 := by
        obtain ⟨c, hc, hb, hr⟩ := hsi
        exact ⟨c, hs_cnt ▸ hc, hb, (hs_other i hne).symm.trans hr⟩
      exact hRows'.unique_listen i at_ r1 row hne hsi' hslot hl1 (hrow'_li.mp hl2)
  have hRows2 : RowsInv mem laws config key s'' cs' (l ++ es ++ [ev]) :=
    rowsInv_after hslot_step hreads' hRows' hreads2 hci2 hcond.changed_rows hchanged_pairs
  have hNB2 : NotBeforeInv mem laws s'' cs' (l ++ es ++ [ev]) :=
    notBefore_after hslot_step hRows' hNB' hcond.changed_nb
  have hDue2 : DueInv mem laws s'' cs' (l ++ es ++ [ev]) :=
    due_after hslot_step hRows' hDue' hcond.changed_due
  have hq2 : HostQueueInv mem laws s'' (l ++ es ++ [ev]) := by
    obtain ⟨ost, host_eq, host_len, host_rep, host_nodup, host_ab1, host_ab2⟩ := hq'.owed_match
    have host_eq2 : TcpProtoSpec.HostCalls.owedState (l ++ es ++ [ev]) = some ost := by
      unfold TcpProtoSpec.HostCalls.owedState at host_eq ⊢
      rw [TcpProtoSpec.HostCalls.owedFrom_append, host_eq]
      simp [TcpProtoSpec.HostCalls.owedFrom, TcpProtoSpec.HostCalls.owedStep, ev]
    obtain ⟨prs, hprs_eq, hprs_nodup, hprs_pend, hprs_mem⟩ := hq'.pending_reports_match
    have hprs_eq2 : TcpProtoSpec.HostCalls.pendingReports (l ++ es ++ [ev]) = some prs := by
      unfold TcpProtoSpec.HostCalls.pendingReports at hprs_eq ⊢
      rw [TcpProtoSpec.HostCalls.pendingReportsFrom_append, hprs_eq]
      rfl
    have hslot_back : ∀ j rj, j ≠ at_ → (SlotSome mem s'' j rj ↔ SlotSome mem s' j rj) := by
      intro j rj hne
      constructor
      · intro ⟨c, hc, hb, hr⟩; exact ⟨c, hs_cnt ▸ hc, hb, (hs_other j hne).symm.trans hr⟩
      · intro ⟨c, hc, hb, hr⟩; exact ⟨c, hs_cnt.symm ▸ hc, hb, (hs_other j hne).trans hr⟩
    refine ⟨⟨ost, host_eq2, by rw [hs_ol]; exact host_len, ?_, host_nodup, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨prs, hprs_eq2, hprs_nodup, ?_, ?_⟩⟩
    · intro k hk
      rw [hs_ow, hs_os]
      exact host_rep k (by rw [← hs_ol]; exact hk)
    · intro nm0 entry hmem0
      obtain ⟨j, rj, ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, hsj, hrec, hrst, hom⟩ := host_ab1 nm0 entry hmem0
      by_cases hje : j = at_
      · subst j
        obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        refine ⟨at_, row', ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, hslot', ?_, ?_, hom⟩
        · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
        · rw [hrow'_reset]; exact hrst
      · exact ⟨j, rj, ends0, seqNo0, tos0, hop0, ts_p0, ts_v0, ts_e0, (hslot_back j rj hje).mpr hsj, hrec, hrst, hom⟩
    · intro j rj ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 hsj hrst
      by_cases hje : j = at_
      · subst j
        obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_reset] at hrst
        have hr := host_ab2 at_ row ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 hslot hrst
        simpa only [slotRecordId, hrow'_gen] using hr
      · exact host_ab2 j rj ends0 seqNo0 tos0 hop0 ts_p0 ts_v0 ts_e0 ((hslot_back j rj hje).mp hsj) hrst
    · intro ⟨j, rj, hsj, hst_ne, hcm_ne⟩
      rw [hs_dm]
      apply hq'.deferred_rows_sync
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        exact ⟨at_, row, hslot, fun hc => hst_ne (hrow'_cl.mpr hc), by rw [← hrow'_cm]; exact hcm_ne⟩
      · exact ⟨j, rj, (hslot_back j rj hje).mp hsj, hst_ne, hcm_ne⟩
    · intro j rj hsj hst_ne hcm_ne
      apply List.mem_append_left
      rw [hs_da]
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        simpa only [slotRecordId, hrow'_gen] using
          hq'.deferred_row_logged at_ row hslot (fun hc => hst_ne (hrow'_cl.mpr hc))
            (by rw [← hrow'_cm]; exact hcm_ne)
      · exact hq'.deferred_row_logged j rj ((hslot_back j rj hje).mp hsj) hst_ne hcm_ne
    · intro j rj hsj hst_ne hcm_ne
      rw [hs_da]
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_eq]
        exact hcore.deferredTwLive (hq'.deferred_tw_live at_ row hslot (fun hc => hst_ne (hrow'_cl.mpr hc))
          (by rw [← hrow'_cm]; exact hcm_ne))
      · exact hq'.deferred_tw_live j rj ((hslot_back j rj hje).mp hsj) hst_ne hcm_ne
    · rw [hs_dm, hs_ol]; exact hq'.deferred_owed_imp
    · rw [hs_dm]; exact hq'.deferred_mask_bits
    · intro hm; rw [hs_dm] at hm; rw [hs_da]; exact hq'.deferred_at_far hm
    · intro hro j rj hsj
      rw [hs_ro] at hro
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_reports]; exact hq'.reports_owed_sound hro at_ row hslot
      · exact hq'.reports_owed_sound hro j rj ((hslot_back j rj hje).mp hsj)
    · intro hao j rj hsj
      rw [hs_ao] at hao
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        rw [hrow'_neg]; exact hq'.advice_owed_sound hao at_ row hslot
      · exact hq'.advice_owed_sound hao j rj ((hslot_back j rj hje).mp hsj)
    · intro j rj hsj
      by_cases hje : j = at_
      · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
        have hpend : rowPendingReports row' = rowPendingReports row := by
          unfold rowPendingReports; rw [hrow'_reports]
        rw [hrow'_reports, hpend]
        exact hprs_pend at_ row hslot
      · exact hprs_pend j rj ((hslot_back j rj hje).mp hsj)
    · intro nm0 r0
      rw [hprs_mem nm0 r0]
      constructor
      · intro ⟨j, rj, hsj, hrec, hmem⟩
        by_cases hje : j = at_
        · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
          have hpend : rowPendingReports row' = rowPendingReports row := by
            unfold rowPendingReports; rw [hrow'_reports]
          refine ⟨at_, row', hslot', ?_, ?_⟩
          · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
          · rw [hpend]; exact hmem
        · exact ⟨j, rj, (hslot_back j rj hje).mpr hsj, hrec, hmem⟩
      · intro ⟨j, rj, hsj, hrec, hmem⟩
        by_cases hje : j = at_
        · subst j; obtain ⟨_, _, _, hsj_row⟩ := hsj; rw [hslot'_row] at hsj_row; obtain rfl := Option.some.inj (ok_inj hsj_row)
          have hpend : rowPendingReports row' = rowPendingReports row := by
            unfold rowPendingReports; rw [hrow'_reports]
          refine ⟨at_, row, hslot, ?_, ?_⟩
          · rw [← hrec]; unfold slotRecordId; rw [hrow'_gen]
          · rw [← hpend]; exact hmem
        · exact ⟨j, rj, (hslot_back j rj hje).mp hsj, hrec, hmem⟩
  have hKept2 : Kept (tcpHostForm config.receive_bytes key) tcpReading (l ++ es ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) := by
    have hhost2 : (tcpHostForm config.receive_bytes key).Allowed (l ++ es ++ [ev]) := by
      refine ⟨⟨cs', hreads2⟩, ⟨hq2.owed_match.choose, hq2.owed_match.choose_spec.1⟩,
        ⟨hq2.pending_reports_match.choose, hq2.pending_reports_match.choose_spec.1⟩, hnd, ?_, ?_⟩
      · exact TcpProtoSpec.HostCalls.unmatchedIcmpOk_append hRel'.kept.allowed.2.2.2.2.1
          (fun x hx ti e => by
            rw [List.mem_singleton] at hx; subst x; exact fun h => nomatch h)
      · exact TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl
    refine TcpLayerTopDataKept.kept_step hRel'.kept hhost2 ?_ ?_ ?_ ?_
    · simp [tcpHostForm, TcpProtoSpec.HostCalls.form, TcpProtoSpec.HostCalls.CallsEv.below,
        Machines.Calls.tookBelow, tcpReading, ev]
    · simp [tcpHostForm, TcpProtoSpec.HostCalls.form, TcpProtoSpec.HostCalls.CallsEv.above,
        Machines.Calls.tookAbove, ev]
    · simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, tcpHostForm, TcpProtoSpec.HostCalls.form,
        TcpProtoSpec.HostCalls.CallsEv.up, ev]
    · simp only [Machines.Calls.downs, List.filterMap_cons, List.filterMap_nil,
        Machines.Calls.Ev.asDown, List.cons_append, List.nil_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, tcpHostForm, TcpProtoSpec.HostCalls.form,
        TcpProtoSpec.HostCalls.CallsEv.down, ev]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      have hbh := build_header_and_len _ _ _ _ row s'.built.plan s'.built
        hready.cold_tx_sound hready.tx_ok hready.built_ok
      have hcast_le : (UScalar.cast UScalarTy.Usize s'.built.plan.text).val ≤ s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_le _ _
      have hlen_le4 : hd.len.val ≤ 4294967295 := by
        have := hready.len_eq; have := hbh.1; have := hbh.2.2.1; omega
      obtain ⟨hrq_src, hrq_dst, hrq_proto, hrq_tos, hrq_hop, hrq_df, hrq_pay⟩ :=
        TcpLayerTopTimersReset.send_of_owed_fields
          ⟨row.ends, 0#u32, 0#u32, 0#u8, tos, hop, false, 0#u32, 0#u32⟩
          hd.len hlen_le4 hd.requested hrq
      have hpair_eq := hmatch0.pair_eq hready.live
      simp only [tcpReading]
      refine ⟨?_, ?_, hrq_proto, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrq_src, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_dst, ← hpair_eq]; dsimp only [endsToPair]; cases row.ends.network <;> rfl
      · rw [hrq_df, hcond.df_eq]
      · rw [hrq_tos, hcond.ds_eq]
      · intro v hv; rw [hrq_hop] at hv; exact hcond.ttl_eq v hv
      · rw [hrq_tos, hcond.ect_eq]
      · rw [hrq_pay, ← hout'_len, hcond.bytes_eq]; simp
  have hnw2 : NoWireClose (toHostLog (l ++ es ++ [ev])) := by
    refine NoWireClose.appendCalls hRel'.no_wire_close ?_
    rw [hev_log]
    exact NoWireClose.conn (fun _ h => by cases h)
  have hnw2_nrc : NoRttClearLog (toHostLog (l ++ es ++ [ev])) := by
    refine NoRttClearLog.appendCalls hRel'.no_rtt_cleared ?_
    rw [hev_log]
    exact NoRttClearLog.conn (fun _ h => by cases h)
  have hOpen2 : OpenFirstLog (toHostLog (l ++ es ++ [ev])) := by
    refine OpenFirstLog.appendCalls hRel'.open_first ?_
    rw [hev_log]
    exact NoActiveOpen.conn (fun _ _ _ _ impossible => by cases impossible)
  have hRel2 : TcpTopRel mem laws config key s'' (l ++ es ++ [ev])
      (h ++ [.down (.request hd.requested), .unsent f]) :=
    ⟨hKept2, hci2, hq2, ⟨cs', hreads2, hRows2, hNB2, hDue2⟩, hnw2, hnw2_nrc, hOpen2⟩
  have hAt2 : (tcpHostForm config.receive_bytes key).At
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) [ev] := by
    intro e he t' ht'
    rw [List.mem_singleton] at he; subst he
    change some hcond.tx.t = some t' at ht'
    rw [← Option.some.inj ht', hcond.t_eq, hclk_eq_form]
  have hOn2 : OnTime (tcpHostForm config.receive_bytes key) (l ++ es) [ev]
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now)
      ((tcpHostForm config.receive_bytes key).clock (l ++ es) now) :=
    unsent_on_time now at_ hclk_le hclk_eq_form hclk'' hci' hreads' hRows' hci2 hq2 hreads2 hRows2
      hslot_step hslot' hcs_nm hmatch0 hmatch2_ex hrow'_gen hrow'_ft hready.live
      hcond.ack_deadlines_live hKept2.allowed.2.2.2.2.1
  exact ⟨hRel2, hAt2, hOn2⟩

end Section4B_UnsentRel

end TcpLayerTopTimersRowUnsent
