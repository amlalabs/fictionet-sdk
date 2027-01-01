import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # The changed slot's clauses, read off its slot facts -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHostDue

set_option autoImplicit false

namespace TcpLayerTopTimersTickSlot

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {places : RowPlaces} {key : Std.Array U8 32#usize} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn}

theorem SlotInv.changedNotBefore {ro ao : Bool}
    (slot : SlotInv laws places key cookieKey deviceMtu cs l s.clock ro ao i row) (inc : Inc Msg) :
    ChangedNotBefore deviceMtu mem laws s cs l i row inc where
  rto_floor active := slot.rto_floor inc active.2
  persist_floor active := slot.persist_floor inc active.2
  persist_at_una active := slot.persist_at_una inc active.2
  time_wait_exact active := slot.time_wait_exact inc active.2
  time_wait_only := slot.time_wait_only
  user_timeout_valid := slot.user_timeout_valid
  idle_positive_and_eligible := slot.idle_positive_and_eligible
  idle_deadlines_exact := slot.idle_deadlines_exact
  rtt_min_floor := slot.rtt_min_floor
  timers_wake_eq := slot.timers_wake_eq

theorem SlotInv.changedDue {ro ao : Bool}
    (slot : SlotInv laws places key cookieKey deviceMtu cs l s.clock ro ao i row) (inc : Inc Msg) :
    ChangedDue deviceMtu mem laws s cs l i row inc where
  owed_conn_replies active := slot.owed_conn_replies inc active.2
  active_open_syn_due active := slot.active_open_syn_due inc active.2
  ack_deadline_armed idx rx active := slot.ack_deadline_armed inc idx rx active.2
  unacked_rto_armed t0 active := slot.unacked_rto_armed inc t0 active.2
  unacked_retransmit_armed active := slot.unacked_retransmit_armed inc active.2
  window_waits active := slot.window_waits inc active.2
  fin_queued_progress active := slot.fin_queued_progress inc active.2
  fin_queued_ready active := slot.fin_queued_ready inc active.2
  text_kept active := slot.text_kept inc active.2
  resend_kept active := slot.resend_kept inc active.2
  unsent_progress active := slot.unsent_progress inc active.2
  pending_reset_tracked := slot.pending_reset_tracked

end TcpLayerTopTimersTickSlot
