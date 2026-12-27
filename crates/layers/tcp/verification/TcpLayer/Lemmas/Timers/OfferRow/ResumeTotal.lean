import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Timers.OfferRow.ResumeOk
import TcpLayer.Lemmas.Timers.Plan.PlanOfTotal
import TcpLayer.Lemmas.Timers.Plan.SendablePickTotal

/-! # `resume_wait` answers on a slot's row that owes a segment (`resume_wait_total`)

The row meets the two bounds of `resume_wait_ok` (`send_text_fits`, `send_edge_fits`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}

theorem send_text_fits (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (slot : SlotSome mem s i row) :
    2 * row.send_buffer.len.val ≤ U64.max := by
  have ring := (rows.slot_wf i row slot).send_ring.1
  have ringLen := (rows.slot_wf i row slot).send_ring.2.1
  have top := TcpLayerTopTimersPlan.u64_max_val
  have usize := TcpLayerTopTimersPlan.usize_max_le_u64_max
  omega

theorem send_edge_fits
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (slot : SlotSome mem s i row)
    (owes : row.owes = true) (noReset : row.reset = .None) (text : row.send_buffer.len ≠ 0#usize) :
    row.incarnation.send.una.val + max row.incarnation.send.window.val row.incarnation.send.taken.val ≤ U64.max := by
  have wf := rows.slot_wf i row slot
  have notClosed : row.state ≠ .Closed := fun closed => by
    have quiet := (wf.closed closed).1
    rw [owes, noReset] at quiet
    cases quiet
  have four : HasFourTuple row.state := by
    cases state : row.state with
    | Closed => exact absurd state notClosed
    | Listen => exact absurd (wf.unconnected_empty.listen state) text
    | _ => trivial
  have live := wf.connected four
  obtain ⟨inc, last, matched, -⟩ := live.matched
  have taken := (matched.edge_sync four fun timeWait => text
    (TcpLayerTopCloseArriveCommon.timeWait_send_clean reads rows notBefore
      ⟨slot, notClosed, last, matched⟩ timeWait).2.2.1).taken_le
  have unaNext := live.una_le_next
  have nextMax := live.next_le_max
  have limit := live.max_lt_limit
  have window := live.send_window_limit
  have top := TcpLayerTopTimersPlan.u64_max_val
  have limitVal := seq.LIMIT_val
  simp only [conn.Conn.send] at unaNext nextMax limit window taken
  omega

theorem resume_wait_total
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (slot : SlotSome mem s i row)
    (owes : row.owes = true) (noReset : row.reset = .None) :
    ∃ out, output.Conn.resume_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok out :=
  resume_wait_ok _ _ _ _ (send_text_fits rows slot) (send_edge_fits reads rows notBefore slot owes noReset)

#print axioms resume_wait_total

end TcpLayerTopTimersOfferRow
