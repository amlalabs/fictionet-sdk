import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded
import TcpLayer.Lemmas.TakeGeneral.RowQuiet

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTwClassify

open TcpLayerTopCloseArriveCommon (arrive_row_with_time_wait_reduce)
open TcpLayerTopCloseSpec (isTimeWaitDue)

/-- An arrival with no selected recipient writes the donor's ordinary receive
result, including the unchanged row when its discard guard is set. -/
theorem take_general_time_wait_donor {M B E R O : Type}
    (mem : memory.Memory M B E R O) (laws : TcpStorageLaws mem) {host clocked stepped : Tcp M B E R O}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce offers : Bool}
    {now clock : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {slot : Usize} {row live after : conn.Conn B E}
    (clockRead : Tcp.step_clock mem host now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (find : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tickHost : Tcp.tick_row_for_take mem clocked slot clock = ok (false, stepped))
    (handoff : Tcp.time_wait_handoff mem stepped slot net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss 0#u32 = ok (offers, none))
    (slotRead : SlotSome mem stepped slot row) (rowState : row.state = .TimeWait)
    (rowClock : row.now = clock)
    (tickRow : (if decide (row.incarnation.timers.wake.val < seq.FAR.val ∧
        row.incarnation.timers.wake.val ≤ clock.val)
      then output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } clock
      else ok { row with now := clock }) = ok live)
    (state : live.state = .TimeWait)
    (notDue : isTimeWaitDue live clock = false)
    (arrived : arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst live decoded seg bytes ce offers = ok (.None, after)) :
    ∃ final,
      Tcp.take_general mem host net bytes syns ce now = ok (.Row slot, final) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count final.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count stepped.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows slot = ok (some after) ∧
      ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows j := by
  obtain ⟨_, _, _, read⟩ := slotRead
  obtain ⟨old, back, readAgain, changeRow⟩ := laws.rows.1 stepped.rows slot
  obtain rfl := Result.ok_injective (readAgain.symm.trans read)
  have noReset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem stepped slot row seg
    read (.inl (by rw [rowState]; trivial))
  have rowState' : row.incarnation.state = .TimeWait := rowState
  have noSynReset : Tcp.listen_syn_would_owe_reset mem stepped slot seg decoded.options.mss = ok false := by
    rw [TcpLayerTier1.opening_syn_would_owe_reset_spec mem stepped slot row seg decoded.options.mss
      read (by rw [rowState']; exact conn.State.noConfusion)]
    simp only [rowState', Bool.and_false]
  have result := TcpLayerTakeGeneralRowQuiet.row_quiet mem clockRead decode segment keep find tickHost
    handoff ((owedLaw laws).as_ref _) (fun _ => ⟨noReset, noSynReset⟩) changeRow
    ((arrive_row_with_time_wait_reduce
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row live stepped.key decoded seg bytes net ce offers clock rowClock state notDue tickRow).trans arrived)
  obtain ⟨count, readAt⟩ := laws.rows.2.1 stepped.rows slot row back changeRow after
  have rowsWritten : (TcpLayerTakeGeneral.written stepped back after).rows = back (some after) := by
    cases pending : after.reports.pending <;> simp only [TcpLayerTakeGeneral.written, pending,
      Bool.false_eq_true, ↓reduceIte]
  refine ⟨TcpLayerTakeGeneral.written stepped back after, result, ?_, ?_, ?_⟩
  · rwa [rowsWritten]
  · rw [rowsWritten]
    simpa using readAt slot
  · intro j different
    rw [rowsWritten]
    simpa only [ite_eq_right different] using readAt j

end TcpLayerTopCloseArriveTwClassify
