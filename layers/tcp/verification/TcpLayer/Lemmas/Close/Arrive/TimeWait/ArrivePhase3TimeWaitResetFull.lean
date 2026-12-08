import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Common.OwedRepliesHeadSynAckOfIssNone
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Arrive.Reopen.ReopenRowSettings
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TimeWait.SlotWfTwStay
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Arrive.Untaken.TakeWithCePhase3ToGeneralReceived
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Handshake.Arrive.Base.TakesArriveOfTakeWithCe
import TcpLayer.Lemmas.Handshake.RowSpecs.CallSetRefused
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.StepNoopEvent
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.RowsInvPlus.TwRecords.SavedEstTwReopen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Calm
import TcpLayer.Lemmas.Timers.Tick.Calm.Rel
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Tcp.TickRowForTake

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveRfc TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveReopenRfc TcpLayerTopCloseArriveCommon
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveTwRfc TcpLayerTopCloseArriveTwSpec
open TcpLayerTopCloseArriveTwClassify
open TcpLayerTopDataRfc (getElem?_snoc_lt take_snoc_of_le lt_length_of_getElem?_snoc_ne)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTimeWait

variable {M Bf Rn Rw Ow : Type}

/-- A full reset queue leaves the segment offered. The observed TIME-WAIT
tick can promote a delayed acknowledgment while keeping the endpoint history. -/
theorem finish_timeWait_full_reset_queue
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row ticked : conn.Conn Bf Rn} {rows : Rw}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64) (b : Bl)
    (rel : TcpTopRel mem laws config key s l h)
    (selected : SlotSome mem s i row) (state : row.state = .TimeWait)
    (same : SameRows mem rows s.rows)
    (mutate : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut rows i = ok (some row, back))
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (tick : TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ticked)
    (keeps : TwPreserved row ticked (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock))
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    (control : (tcpHostForm config.receive_bytes key).controlOnly l
      (tcpReading.below (downs h) (.record b)))
    (arrive : (tcpTakes mem).arrive s now b =
      ok (.Done, { s with clock := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, rows := back (some ticked) }))
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l)
    (unaMax : row.send.una = row.send.max) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b := by
  let eff := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  let started : Tcp M Bf Rn Rw Ow := { s with clock := eff, rows := rows }
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  have effVal : eff.val = max s.clock.val (callTime now) :=
    (TcpLayerStepClock.effNow_val s now).trans (Nat.max_comm _ _)
  obtain ⟨clockRel, atTime, onTime, reads1, rows1, nb1, due1⟩ :=
    TcpLayerTopHandshakeSpecs.step_noop_event_with
    (xs := [.offered b]) now eff event rel effVal rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ _ impossible => by simp [event] at impossible)
    (unmatchedIcmpOk_append rel.kept.allowed.2.2.2.2.1 (by simp [event]))
    (by simp [event, CallsEv.below, tookBelow]) (by simp [event, CallsEv.above, tookAbove])
    (by simp [event, CallsEv.up, ups]) (by simp [event, CallsEv.down, downs]) hR hRows hNb hDue
  have eqStart : TcpLayerTopHandshakeRowSpecs.TcpRowsEquiv mem started { s with clock := eff } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, same.1, same.2, rfl⟩
  obtain ⟨startRel, startRows, startNb, startDue⟩ :=
    TcpLayerTopHandshakeRowSpecs.tcpTopRel_of_rowsEquiv_with eqStart clockRel rows1 nb1 due1
  have rowLe : row.now.val ≤ eff.val := by
    have before := rel.clock_inv.row_now_le i row selected
    rw [effVal]
    exact Nat.le_trans before (Nat.le_max_left _ _)
  obtain ⟨count, counted, index, read⟩ := selected
  have startSlot : SlotSome mem started i row :=
    ⟨count, same.1.trans counted, index, (same.2 i).trans read⟩
  have four : HasFourTuple row.state := by rw [state]; trivial
  have timeWaitNotDue : ¬ ((row.timers.time_wait.val ≤ eff.val ∧ row.timers.time_wait.val < seq.FAR.val) ∨
      (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)) := by
    have n := notDue
    unfold isTimeWaitDue at n
    rw [state] at n
    simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at n
    rintro (before | atFar)
    · exact n.1.elim (fun notFinite => notFinite before.2) (fun notReached => notReached before.1)
    · exact n.2.elim (fun notFar => notFar atFar.1) (fun flag => by
        change row.incarnation.tw_at_far = false at flag
        rw [flag] at atFar
        cases atFar.2)
  have startSlotInv := TcpLayerTopTimersTickSlot.slotInv_of_invs
    startRel.clock_inv startRel.host_queue startRows startNb startDue startSlot
  have notKaAbort : ¬ TcpLayerTopTimersTickRow.KeepAliveAbortDue row eff := by
    obtain ⟨e1, _, e3, e4, -⟩ := startSlotInv.idle_deadlines_exact
    exact TcpLayerTopTimersTickRow.not_keepAliveAbortDue_of_not_eligible
      (fun h => by rcases h with h | h | h <;> exact conn.State.noConfusion (state.symm.trans h))
      ⟨e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩
  have calm : TcpLayerTopTimersTickCalm.TickCalm
      { row with now := if eff > row.now then eff else row.now } eff := by
    refine ⟨fun due => timeWaitNotDue due.2, fun _ => ⟨?_, ?_, notKaAbort, ?_⟩,
      TcpEffect.not_fin_wait_2_due_of_state (by change row.state ≠ .FinWait2; rw [state]; exact conn.State.noConfusion)⟩
    · exact fun due => notIdle ⟨due.2, due.1⟩
    · intro due
      exact due.2.2.2.1 state
    · intro due
      have finite : row.incarnation.timers.retransmit.val < seq.FAR.val := due.2
      rw [farRto] at finite
      exact (Nat.lt_irrefl _ finite).elim
  have stepped :
      let X := TcpLayerTickRowForTake.raiseFlags ticked { started with rows := back (some ticked) }
      TcpTopRel mem laws config key X (l ++ [event]) (h ++ [.offered b]) ∧
        RowsInv mem laws config key X cs (l ++ [event]) ∧
        NotBeforeInv mem laws X cs (l ++ [event]) ∧ DueInv mem laws X cs (l ++ [event]) := by
    intro X
    change (if (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ row.incarnation.tw_at_far = true) then
      output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if eff > row.now then eff else row.now } eff = ok ticked
      else ticked = { row with now := if eff > row.now then eff else row.now }) at tick
    by_cases fires : (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (eff = seq.FAR ∧ row.incarnation.tw_at_far = true)
    · simp only [fires, ↓reduceIte] at tick
      exact TcpLayerTopTimersTickCalmRel.tick_row_calm_rel startRel reads1 startRows startNb startDue
        rfl startSlot mutate four calm tick
    · simp only [fires, ↓reduceIte] at tick
      subst tick
      exact TcpLayerTopTimersTickHost.tick_row_quiet_rel_with_records startRel reads1 startRows startNb
        startDue rfl startSlot mutate
  have reports : (ticked.reports.pending || s.reports_owed) = s.reports_owed := by
    rw [keeps.reports]
    cases flag : s.reports_owed
    · have absent := rel.host_queue.reports_owed_sound flag i row ⟨count, counted, index, read⟩
      simp [absent]
    · simp
  have advice : (ticked.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    rw [keeps.retrans]
    cases flag : s.advice_owed
    · have absent := rel.host_queue.advice_owed_sound flag i row ⟨count, counted, index, read⟩
      simp [absent]
    · simp
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  have final : (TcpLayerTickRowForTake.raiseFlags (M := M) ticked
      { started with rows := back (some ticked) } : Tcp M Bf Rn Rw Ow) =
      { s with clock := eff, rows := back (some ticked) } := by
    simp only [TcpLayerTickRowForTake.raiseFlags, started, reports, advice]
  obtain ⟨steppedRel, steppedRows, steppedNb, steppedDue⟩ := stepped
  rw [final] at steppedRel steppedRows steppedNb steppedDue
  -- The records: the row is the TIME-WAIT row ticked with `TwPreserved`, the records `cs` unchanged.
  have write := TcpLayerTopTimersTickHost.slotUpdate_raise (laws := laws) (s := started)
    (row1 := ticked) mutate
  have records : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs
      { s with clock := eff, rows := back (some ticked) } (l ++ [event]) :=
    ⟨cs, reads1, steppedRows, steppedNb, steppedDue, fun hold =>
      TcpLayerTopRowsInvPlusClose.recordsInv_tw_preserved hold (write.count.trans same.1)
        (fun j ne => (write.other j ne).trans (same.2 j)) ⟨count, counted, index, read⟩
        write.at_row state keeps rowLe unaMax⟩
  exact ⟨.Done, { s with clock := eff, rows := back (some ticked) }, arrive, trivial,
    Or.inr ⟨rfl, prepare positive, control, [event], ⟨steppedRel, records⟩, atTime, onTime⟩⟩

/-- A fresh SYN with no send room is left offered while the reset queue is full. -/
theorem arrive_phase3_timeWait_reset_full
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize)
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (rel : TcpTopRel mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (target : TargetsRow mem s b i row hasFin)
    (timeWait : row.state = .TimeWait)
    (notDue : isTimeWaitDue row (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) = false)
    (notIdle : ¬ (row.user_timeout_at.val < seq.FAR.val ∧
      row.user_timeout_at.val ≤ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val))
    (unicast : DestinationUnicast b)
    (farRto : row.incarnation.timers.retransmit = seq.FAR)
    (noRoom : ∀ decoded seg, TcpLayerTopCloseArriveReopen.ReopenInput mem s b i decoded seg →
      canReopenTw row seg = true ∧ TcpLayerTopCloseArriveReopen.reopenSendRoom row decoded seg = 0)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (prepare : 0 < s.owed_len.val → OwesPrepare (tcpTakes mem) s now)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNb : NotBeforeInv mem laws s cs l) (hDue : DueInv mem laws s cs l) :
    TcpLayerTopRowsInvPlus.ArriveOblRecords mem laws config key s cs l h now b := by
  let eff := if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock
  have clockLe : s.clock.val ≤ eff.val := by
    dsimp only [eff]
    split
    · rename_i later
      exact Nat.le_of_lt later
    · exact Nat.le_refl _
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, transport, addresses, readNetwork, data,
    decode, readSyns, admitted, found, selected, fin⟩ := target
  obtain ⟨_, _, _, offset, _⟩ := decode_received_ok_hdr_facts decode
  obtain ⟨seg, readSeg, _, _, readFlags, _, _, _, _, _⟩ := seg_of_spec decoded bytes offset
  obtain ⟨fresh, zero⟩ := noRoom decoded seg
    ⟨proto, dg, src, dst, net, bytes, sy, transport, addresses, readNetwork, data, decode,
      readSeg, readSyns, admitted, found⟩
  have segAdmitted : syn_ignored seg.flags sy net = ok false := by rw [readFlags]; exact admitted
  have readCe : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit addresses readNetwork
  obtain ⟨segment, wire, _, _, _, flags, _, _, _, sourcePort, destinationPort⟩ :=
    decode_received_seg_facts decode readSeg
  have noRst : segment.header.flags.rst = false := by
    have scope := (Bool.and_eq_true_iff.mp fresh).1
    simp only [reopenTwScope, TcpLayerTier1.timeWaitSynScope, Bool.and_eq_true,
      Bool.not_eq_true'] at scope
    rw [flags]
    exact scope.2.1.2
  have reads := hR
  have invariants := hRows
  have notBefore := hNb
  have four : HasFourTuple row.state := by rw [timeWait]; trivial
  have readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) := by
    obtain ⟨_, _, _, read⟩ := selected
    exact read
  obtain ⟨inc, last, matched, _⟩ := ((invariants.slot_wf i row selected).connected four).matched
  have active : ActiveRowInc mem laws s cs l i row inc := by
    refine ⟨selected, ?_, last, matched⟩
    rw [timeWait]
    exact conn.State.noConfusion
  obtain ⟨unaMax, _, _, keepAlive, idle, _, _, _, _⟩ :=
    timeWait_send_facts reads invariants notBefore active timeWait
  have closing : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ hasFin = true) :=
    Or.inl (by rw [timeWait]; trivial)
  obtain ⟨rows, same, take⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now decode found selected fin closing
  have reports : row.reports.pending = true → s.reports_owed = true := by
    cases flag : s.reports_owed
    · intro pending
      have absent := rel.host_queue.reports_owed_sound flag i row selected
      rw [pending] at absent
      cases absent
    · exact fun _ => rfl
  have advice : row.retrans.negative_advice_owed = true → s.advice_owed = true := by
    cases flag : s.advice_owed
    · intro pending
      have absent := rel.host_queue.advice_owed_sound flag i row selected
      rw [pending] at absent
      cases absent
    · exact fun _ => rfl
  obtain ⟨ticked, final, untaken, kept, _, _, _, back, mutate, finalRows, run⟩ :=
    TcpLayerTopCloseArriveReopen.take_general_reopen_reset_queue_full mem laws s rows net bytes sy
      (dgCeBit dg) eff same decode readSeg segAdmitted found readRow timeWait
      (Nat.le_trans (rel.clock_inv.row_now_le i row selected) clockLe) notDue notIdle keepAlive idle farRto
      zero reports advice full fresh
  have arrived : (tcpTakes mem).arrive s now b = ok (.Done, { s with clock := eff, rows := final }) := by
    rw [transport]
    exact takes_arrive_of_take_with_ce mem s { s with clock := eff, rows := final } now proto dg
      addresses readNetwork data readSyns readCe (take.trans untaken)
      (unicast _ _ _ _ _ transport addresses readNetwork)
  rw [finalRows] at arrived
  obtain ⟨localPort, remotePort, directions⟩ :=
    find_for_conn_ends mem s net decoded.fields.source_port decoded.fields.destination_port i row found selected four
  have reversed : NetMatches net row.ends.network := by
    cases hn : net <;> cases hr : row.ends.network <;> rw [hn, hr] at directions <;>
      unfold NetMatches at directions ⊢ <;> first | exact False.elim directions | exact ⟨directions.2.symm, directions.1.symm⟩
  obtain ⟨_, _, _, readAddresses, readFamily, _, _, family⟩ := dg_addresses_ok dg
  rw [addresses] at readAddresses
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective readAddresses)
  rw [readNetwork] at readFamily
  obtain rfl := Option.some.inj (Result.ok_injective readFamily)
  obtain ⟨remote, local_, _⟩ := pair_addrs_and_network_of_match family reversed
  have pair := matched.pair_eq four
  have split : ∃ pre, cs (slotRecordId i row) = pre ++ [inc] := by
    have nonempty : cs (slotRecordId i row) ≠ [] := by
      intro empty
      rw [empty] at last
      cases last
    rw [List.getLast?_eq_some_getLast nonempty] at last
    exact ⟨_, ((List.dropLast_append_getLast nonempty).symm.trans
      (congrArg (fun c => _ ++ [c]) (Option.some.inj last)))⟩
  obtain ⟨pre, split⟩ := split
  have control := timeWait_controlOnly (h := h) (proto := proto) reads active split timeWait
    addresses readNetwork data wire (pair ▸ local_) (pair ▸ remote)
    (by rw [← pair, destinationPort]; unfold endsToPair; rw [localPort])
    (by rw [← pair, sourcePort]; unfold endsToPair; rw [remotePort]) noRst
  rw [← transport] at control
  exact finish_timeWait_full_reset_queue now b rel selected timeWait same mutate notDue notIdle farRto
    run kept full prepare control arrived hR hRows hNb hDue unaMax

end TcpLayerTopCloseArriveTimeWait
