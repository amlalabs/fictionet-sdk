import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Frame.Host.Due

/-!
# The changed slot's timer and due clauses from `ProcRowOk`

`ProcRowOk` of a row states, at its slot, every per-slot clause of
`NotBeforeInv` and `DueInv`; `ChangedNotBefore` and `ChangedDue`
(`TcpLayerTopFrameHostDue`) are the same clauses as the frame lemmas
`notBefore_after_slots` and `due_after_slots` take them, under the slot's
activity. `changedNotBefore_of_procRowOk` and `changedDue_of_procRowOk` read the
second from the first.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralProcRow TcpLayerTopFrameHostDue

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {s' : Tcp M Bf Rn Rw Ow}
  {cs' : Nat → List (Inc Msg)} {l' : List (CallsEv Msg)} {at_ : Usize} {row' : conn.Conn Bf Rn}
  {inc' : Inc Msg}

/-- The `NotBeforeInv` clauses of the slot, from its `ProcRowOk` and its persist timer. -/
theorem changedNotBefore_of_procRowOk
    (hok : ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ row' inc') (wake : PersistWake s'.clock row') :
    ChangedNotBefore deviceMtu mem laws s' cs' l' at_ row' inc' where
  rto_floor := fun _ => hok.rto_floor
  persist_floor := fun _ => hok.persist_floor
  persist_at_una := fun _ => wake
  time_wait_exact := fun _ => hok.time_wait_exact
  time_wait_only := hok.time_wait_only
  user_timeout_valid := hok.user_timeout_valid
  idle_positive_and_eligible := hok.idle_positive_and_eligible
  idle_deadlines_exact := hok.idle_deadlines_exact
  rtt_min_floor := hok.rtt_min_floor
  timers_wake_eq := hok.timers_wake_eq

/-- The `DueInv` clauses of the slot, from its `ProcRowOk`: no expiry waits for its answer, and no octet has been
counted for Timestamps yet. -/
theorem changedDue_of_procRowOk
    (hok : ProcRowOk mem laws config key cookieKey deviceMtu s' l' at_ row' inc')
    (answered : RetransmittedOnExpiry inc'.agreed (entries inc'.log)) (stamps : row'.send_cold.ts_bytes_at = 0#u64)
    (waits : WindowWaits row' inc'.agreed (entries inc'.log)) :
    ChangedDue deviceMtu mem laws s' cs' l' at_ row' inc' where
  owed_conn_replies := fun _ => hok.owed_conn_replies
  active_open_syn_due := fun _ => hok.active_open_syn_due
  ack_deadline_armed := fun idx rx _ => hok.ack_deadline_armed idx rx
  unacked_rto_armed := fun t0 _ => hok.unacked_rto_armed t0
  unacked_retransmit_armed := fun _ => hok.unacked_retransmit_armed
  zwp_armed := fun b _ => hok.zwp_armed b
  window_waits := fun _ => waits
  fin_queued_progress := fun _ => hok.fin_queued_progress
  fin_queued_ready := fun _ => hok.fin_queued_ready
  text_kept := fun _ => hok.text_kept
  resend_kept := fun _ => .of_owed hok.resend_owed (.inl answered)
    ⟨fun _ => by rw [stamps]; exact Nat.zero_le _, fun _ armed => by
      obtain ⟨_, -, floor⟩ := hok.rto_floor armed
      have := seq.FAR_val
      have := le_rtoFloorOf row'
      rw [stamps]
      change 0 < _
      omega⟩
  unsent_progress := fun _ => hok.unsent_progress
  pending_reset_tracked := hok.pending_reset_tracked

end TcpLayerCookieInv
