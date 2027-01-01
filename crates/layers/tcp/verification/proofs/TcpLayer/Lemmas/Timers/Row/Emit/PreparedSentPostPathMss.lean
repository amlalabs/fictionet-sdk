import TcpLayer.Lemmas.Timers.Row.Emit.EmitRowWireSpec
import TcpLayer.Lemmas.Timers.Burst.Host.PreparedRowReadyPathMss

/-! # The committed send of a prepared row with path MSS and wait marker updated

A size refusal can update the path MSS before the selected row is sent. The refusal also
clears the wait marker. The send premises are preserved by both updates. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerStepClock (effNow)
open TcpLayerTopTimersBurst (rowAtClock rowAtClock_same)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem prepared_sent_post_of_run_resolution_fields {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {events es : List (CallsEv Msg)} {history : List LayerEv}
    {i : Usize} {row after : conn.Conn Bf Rn}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading))
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s events history)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpTopRel mem laws config key cookieKey deviceMtu s' (events ++ es) history)
    (selected : s'.prepared = .Row i) (present : SlotSome mem s' i row)
    (flight : RowFlightWf (runsLaw laws) row) (p : U64) (token : U128)
    (soft : Option fictionet_interface_datagrams.IcmpMessage) (changed : Bool) (reports : conn.Reports)
    (actual : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (rowAtClock (effNow s' now) { row with incarnation.send_cold.path_mss := p, incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports }) s'.built
      (effNow s' now) = ok after) :
    SentCorePreserved (rowAtClock (effNow s' now) { row with incarnation.send_cold.path_mss := p, incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports })
        after ∧
    SentFlightPost (runsLaw laws) mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      (rowAtClock (effNow s' now) { row with incarnation.send_cold.path_mss := p, incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports }) after
      s'.built.plan := by
  obtain ⟨selectedRow, selectedSlot, ready, _, span, _, effective, clock, _⟩ :=
    prepare_row_origin_spec now hd i rel prep selected nextRel
  have same : selectedRow = row := by
    obtain ⟨_, _, _, selectedRead⟩ := selectedSlot
    obtain ⟨_, _, _, rowRead⟩ := present
    exact Option.some.inj (ok_inj (selectedRead.symm.trans rowRead))
  subst selectedRow
  have unchanged : rowAtClock (effNow s' now) { row with incarnation.send_cold.path_mss := p, incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports } =
      { row with incarnation.send_cold.path_mss := p, incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports } := by
    rw [effective]
    exact rowAtClock_same (row := { row with incarnation.send_cold.path_mss := p, incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports }) clock
  rw [unchanged, effective] at actual
  rw [unchanged]
  obtain ⟨_, _, rows, _, _⟩ := nextRel.witness
  have rowWf := rows.slot_wf i row present
  have connected := rowWf.connected ready.live
  have queuedEnd : textStart row + row.send_buffer.len.val < seq.LIMIT.val := by
    obtain ⟨_, bound⟩ := connected.send_room
    unfold sendEnd at bound
    omega
  obtain ⟨result, native, core, post⟩ := sent_total_and_core _ _ _ _ (runsLaw laws)
    { row with incarnation.send_cold.path_mss := p, incarnation.wait_v6 := token, incarnation.soft_error := soft, changed, reports } s'.built _ s'.clock ((ready.path_mss p).resolution_fields token soft changed reports)
    (rows.cold_mask_sound i row present) rowWf.sack_board
    (span_of_room connected.send_room) span connected.receive_shift_le connected.edge_lt_limit
    connected.next_le_edge connected.congestion_wf.1 flight queuedEnd connected.iss_min
  obtain rfl := ok_inj (actual.symm.trans native)
  exact ⟨core, post⟩

end TcpLayerTopTimersRowEmit
