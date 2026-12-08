import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Close.Arrive.Common.CannotReopen
import TcpLayer.Lemmas.Tier1.ListenSynWouldOweResetDecoded

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopCloseArriveTwClassify

open TcpLayerTopCloseArriveCommon (TwPreserved arrive_row_with_time_wait_reduce)
open TcpLayerTopCloseSpec (isTimeWaitDue)

/-- A stale SYN leaves the matched TIME-WAIT row selected. The listener read
supplies the timestamp offer for both the handoff decision and the row arrival. -/
theorem take_general_stale_time_wait_syn {M B E R O : Type}
    (mem : memory.Memory M B E R O) {host clocked stepped : Tcp M B E R O}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now clock : U64} {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {slot listener : Usize} {row next live : conn.Conn B E}
    {back : Option (conn.Conn B E) → R} {owed : Slice Owed}
    {tos : U8} {hop : Option U8} {tsVal : U32}
    (clockRead : Tcp.step_clock mem host now = ok (clock, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (keep : syn_ignored seg.flags syns net = ok false)
    (find : Tcp.find_for mem clocked net decoded.fields.source_port
      decoded.fields.destination_port = ok (some slot))
    (tickHost : Tcp.tick_row_for_take mem clocked slot clock = ok (false, stepped))
    (readRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows slot = ok (some row))
    (findListener : Tcp.find_for_with true mem stepped net decoded.fields.source_port
      decoded.fields.destination_port = ok (some listener))
    (readListener : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows listener =
      ok (some next))
    (state : row.incarnation.state = .TimeWait)
    (eligible : TcpLayerTier1.timeWaitSynScope row seg = true)
    (stale : TcpLayerTier1.timeWaitSynFresh row seg next.settings.offer_timestamps = false)
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref stepped.owed = ok owed)
    (room : stepped.owed_len = Slice.len owed →
      Tcp.row_would_owe_reset mem stepped slot seg = ok false ∧
      Tcp.listen_syn_would_owe_reset mem stepped slot seg decoded.options.mss = ok false)
    (changeRow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut stepped.rows slot =
      ok (some row, back))
    (rowClock : row.now = clock)
    (tickRow : (if decide (row.incarnation.timers.wake.val < seq.FAR.val ∧
        row.incarnation.timers.wake.val ≤ clock.val)
      then output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } clock
      else ok { row with now := clock }) = ok live)
    (preserved : TwPreserved row live clock)
    (notDue : isTimeWaitDue live clock = false)
    (fields : TcpLayerTakeGeneral.ResetFields mem live tos hop tsVal) :
    Tcp.take_general mem host net bytes syns ce now =
      ok (.Row slot, TcpLayerTakeGeneral.written stepped back live) := by
  have flags := (Bool.and_eq_true_iff.mp eligible).2
  simp only [Bool.and_eq_true] at flags
  obtain ⟨⟨⟨syn, _⟩, _⟩, _⟩ := flags
  have hasSyn : (seg.flags &&& arrive.SYN != 0#u8) = true := by
    have read := TcpLayerTier1.has_syn seg.flags
    rw [TcpLayerHas.has_eq, syn] at read
    exact Result.ok_injective read
  have cannotHandOff : arrive.Conn.may_hand_off_time_wait
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row seg next.settings.offer_timestamps = ok false := by
    rw [TcpLayerTier1.may_hand_off_time_wait_rfc]
    change ok (TcpLayerTier1.timeWaitSynScope row seg &&
      TcpLayerTier1.timeWaitSynFresh row seg next.settings.offer_timestamps) = ok false
    simp only [stale, Bool.and_false]
  have handoff : Tcp.time_wait_handoff mem stepped slot net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss 0#u32 =
      ok (.Ok (next.settings.offer_timestamps, none)) := by
    rw [TcpEffect.time_wait_handoff_eq]
    simp only [hasSyn, ↓reduceIte, readRow, bind_ok, state, findListener, readListener,
      cannotHandOff, Bool.false_eq_true]
  have arrived := (arrive_row_with_time_wait_reduce
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row live stepped.key decoded seg bytes net ce next.settings.offer_timestamps clock
      rowClock preserved.state notDue tickRow).trans
    (TcpLayerTier1.time_wait_syn_stale_silent
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      live decoded seg bytes ce next.settings.offer_timestamps
      ((preserved.reopen_scope_eq state seg).trans eligible)
      ((preserved.reopen_freshness_eq seg next.settings.offer_timestamps).trans stale))
  exact TcpLayerTakeGeneral.take_general_row_eq mem host clocked stepped net bytes syns ce now clock
    decoded seg slot next.settings.offer_timestamps owed row live back .None tos hop tsVal
    clockRead decode segment keep find tickHost handoff view room changeRow arrived fields

end TcpLayerTopCloseArriveTwClassify
