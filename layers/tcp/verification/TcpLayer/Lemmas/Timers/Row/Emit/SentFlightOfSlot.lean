import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Timers.Row.Emit.SentTotalAndCore
import TcpLayer.Lemmas.Cookie.Tag

/-! # The flight table of a seated row after `Conn::sent`

`sent_flight_post_of_slot`: for a seated row with a four-tuple and a ready
plan, the row `Conn::sent` returns has the flight facts `SentFlightPost`,
from the slot clauses of `RowsInv`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersRowEmit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

theorem sent_flight_post_of_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i len : Usize} {row after : conn.Conn Bf Rn} {built : output.Built} {now : U64}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (present : SlotSome mem s i row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (run : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built now = ok after) :
    SentFlightPost (runsLaw laws) mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst row after built.plan := by
  have rowWf := rows.slot_wf i row present
  have connected := rowWf.connected ready.live
  have queuedEnd : textStart row + row.send_buffer.len.val < seq.LIMIT.val := by
    obtain ⟨_, bound⟩ := connected.send_room
    unfold sendEnd at bound
    omega
  obtain ⟨after', run', _, post⟩ := sent_total_and_core _ _ _ _ (runsLaw laws) row built len now
    ready (rows.cold_mask_sound i row present) rowWf.sack_board
    (span_of_room connected.send_room) span connected.receive_shift_le connected.edge_lt_limit
    connected.next_le_edge connected.congestion_wf.1 rowWf.flight.planning.bounds queuedEnd
    connected.iss_min
  rw [run] at run'
  obtain rfl := ok_inj run'
  exact post

end TcpLayerTopTimersRowEmit

#print axioms TcpLayerTopTimersRowEmit.sent_flight_post_of_slot
