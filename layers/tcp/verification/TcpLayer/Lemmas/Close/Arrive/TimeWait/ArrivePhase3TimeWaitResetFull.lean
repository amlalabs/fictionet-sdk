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
import TcpLayer.Lemmas.Close.Arrive.TimeWait.LiveTickWithRecords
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
  obtain ⟨steppedRel, reads, steppedRows, steppedNb, steppedDue, carry, atTime, onTime⟩ :=
    live_timeWait_tick_with_records now [.offered b]
      (by simp [tookBelow]) (by simp [tookAbove]) rfl rfl rel selected state same mutate
      notDue notIdle farRto tick keeps hR hRows hNb hDue unaMax
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  let event : CallsEv Msg := .clockTick ((tcpHostForm config.receive_bytes key).clock l now)
  have records : TcpLayerTopRowsInvPlus.RecordsStep mem laws config key s cs
      { s with clock := TcpLayerStepClock.effNow s now, rows := back (some ticked) } (l ++ [event]) :=
    ⟨cs, reads, steppedRows, steppedNb, steppedDue, carry⟩
  exact ⟨.Done, _, arrive, trivial,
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
