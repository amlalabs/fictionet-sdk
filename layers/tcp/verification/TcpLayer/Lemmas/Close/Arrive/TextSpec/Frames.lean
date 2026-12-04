import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Far
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.HoldSack
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Data.Runs.Mem
/-! # TcpLayerTopCloseArriveTextSpec: TextHostFrame, TextTimerFrame and TakenTimers -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec TcpLayerTopCloseArriveAckSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Host row fields that survive a text stage that leaves the peer FIN pending. -/
structure TextHostFrame {B E : Type} (before after : conn.Conn B E) : Prop where
  generation : after.generation = before.generation
  ends : after.ends = before.ends
  clock : after.now = before.now
  advice : after.retrans.negative_advice_owed = before.retrans.negative_advice_owed
  deferred : (after.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (before.cold_mask.val &&& conn.COLD_DEFERRED.val)

theorem TextHostFrame.trans {B E : Type} {a b c : conn.Conn B E}
    (first : TextHostFrame a b) (second : TextHostFrame b c) : TextHostFrame a c :=
  ⟨second.generation.trans first.generation, second.ends.trans first.ends,
    second.clock.trans first.clock, second.advice.trans first.advice,
    second.deferred.trans first.deferred⟩

/-- The record updates and timers of text that leaves the peer FIN pending. -/
structure TextTimerFrame {B E : Type} (before after : conn.Conn B E) : Prop where
  shape : after = { before with
    changed := after.changed
    incarnation.ack_owed := after.ack_owed
    incarnation.cold_mask := after.cold_mask
    incarnation.timers := after.timers
    incarnation.recv.next := after.recv.next
    incarnation.recv.unacknowledged := after.recv.unacknowledged
    recv_buffer := after.recv_buffer
    early := after.early }
  retransmit : after.timers.retransmit = before.timers.retransmit
  persist : after.timers.persist = before.timers.persist
  time_wait : after.timers.time_wait = before.timers.time_wait
  idle : after.timers.idle = before.timers.idle
  wake : (after.timers.wake.val = min after.timers.retransmit.val
      (min after.timers.ack.val (min after.timers.time_wait.val (min after.timers.persist.val after.timers.idle.val)))) ∨
    after.timers = before.timers

theorem TextTimerFrame.trans {B E : Type} {a b c : conn.Conn B E}
    (first : TextTimerFrame a b) (second : TextTimerFrame b c) : TextTimerFrame a c := by
  refine ⟨second.shape.trans (by rw [first.shape]), second.retransmit.trans first.retransmit,
    second.persist.trans first.persist, second.time_wait.trans first.time_wait,
    second.idle.trans first.idle, ?_⟩
  rcases second.wake with settled | same
  · exact Or.inl settled
  · rw [same]
    exact first.wake

/-- The timers `text_taken` leaves on a row `c` (`text_taken_total_spec`): the
retransmission, TIME-WAIT, persist and idle timers kept, the wake settled
over them or the timers unchanged. -/
structure TakenTimers (c : conn.Conn B E) (tm : conn.Timers) : Prop where
  retransmit : tm.retransmit = c.timers.retransmit
  time_wait : tm.time_wait = c.timers.time_wait
  persist : tm.persist = c.timers.persist
  idle : tm.idle = c.timers.idle
  wake : (tm.wake.val = min tm.retransmit.val
      (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val)))) ∨
    tm = c.timers

end ConnText

end TcpLayerTopCloseArriveTextSpec
