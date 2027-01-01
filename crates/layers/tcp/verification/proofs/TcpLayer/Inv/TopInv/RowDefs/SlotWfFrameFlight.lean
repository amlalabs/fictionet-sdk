import TcpLayer.Inv.TopInv.RowDefs.SlotWf

/-! # `RowSlotWfWith.frame_flight`: the slot frame for a step that changes the flight table

`RowSlotWfWith.frame` takes the flight table kept. A step that keeps every
other field the frame reads but changes the table (a retransmission timeout
cancels the path retry, `Flight::cancel_retry`) states the new row's `flight`
clause instead. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

theorem RowSlotWfWith.frame_flight
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : RowPlaces}
    {matched matched' : Prop} {row row' : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row)
    (recv_buffer : row'.recv_buffer = row.recv_buffer)
    (send_buffer : row'.send_buffer = row.send_buffer)
    (early : row'.early = row.early) (sacked : row'.sacked = row.sacked)
    (recv : row'.recv = row.recv) (send : row'.send = row.send)
    (ack_delay_ms : row'.ack_delay_ms = row.ack_delay_ms)
    (settings : row'.settings = row.settings) (challenge : row'.challenge = row.challenge)
    (keep_alive_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (user_timeout_ms : row'.user_timeout_ms = row.user_timeout_ms) (idle : row'.idle = row.idle)
    (closed : row'.state = .Closed →
      row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
      row'.timers.wake = seq.FAR ∧ (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (listener : row'.state = .Listen → row'.timers.wake = seq.FAR ∧ matched')
    (connected : HasFourTuple row'.state → ConnectedRowWfWith laws matched' row')
    (flight : FlightSlotWf (runsLaw laws) row'.flight row'.send.iss row'.send.una row'.send.max
      row'.send_buffer.len)
    (initial : row'.send_cold.iw_sent = row.send_cold.iw_sent := by rfl)
    (ends : ¬ HasFourTuple row'.state → ¬ HasFourTuple row.state := by exact id)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff := by rfl)
    (letGo : LetGo row → LetGo row' := by exact id) :
    RowSlotWfWith laws config matched' row' where
  deferred_first := by rw [handoff, send]; exact h.deferred_first
  unconnected_empty := h.unconnected_empty.of_frame ends (by rw [send_buffer]) handoff
  recv_ring := by rw [recv_buffer]; exact h.recv_ring
  send_ring := by rw [send_buffer]; exact h.send_ring
  recv_storage := by rw [recv_buffer]; exact h.recv_storage
  send_storage := by rw [send_buffer]; exact h.send_storage
  stored := h.stored.kept (by simp only [TcpLayerTopStart.placesOf, recv_buffer, send_buffer, early, sacked]) letGo
  sack_board := by simpa only [TcpLayerSackInv.SackBoardInv, send, sacked] using h.sack_board
  early_runs := by rw [recv, recv_buffer, early]; exact h.early_runs
  ack_delay_le := by rw [ack_delay_ms]; exact h.ack_delay_le
  challenge_le := by rw [settings, challenge]; exact h.challenge_le
  keep_alive_ms_ok := by rw [keep_alive_ms]; exact h.keep_alive_ms_ok
  user_timeout_ms_ok := by rw [user_timeout_ms]; exact h.user_timeout_ms_ok
  keep_alive_intvl_ms_ok := by rw [settings]; exact h.keep_alive_intvl_ms_ok
  keep_alive_probes_ok := by rw [settings]; exact h.keep_alive_probes_ok
  idle_off_iff := by rw [idle, keep_alive_ms, user_timeout_ms]; exact h.idle_off_iff
  closed := closed
  listener := listener
  connected := connected
  flight := flight
  initial_none := h.initial_none.of_frame (by rw [send]) initial (by rw [send])

end TcpLayerTopInv
