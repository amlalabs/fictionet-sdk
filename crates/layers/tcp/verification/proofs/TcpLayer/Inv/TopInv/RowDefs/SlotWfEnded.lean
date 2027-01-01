import TcpLayer.Inv.TopInv.RowDefs.SlotWf
import TcpLayer.Effect.Conn.TimersNone

/-! # `RowSlotWfWith.ended`: the slot frame for a step that ends the connection

A row put in CLOSED has its timers off, its flight table cleared and no text. The step states its two buffers, its
runs and its notes; the rest is as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

theorem RowSlotWfWith.ended
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : RowPlaces}
    {matched matched' : Prop} {row row' : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row)
    (recv_ring : RingSized row'.recv_buffer) (send_ring : RingSized row'.send_buffer)
    (empty : row'.send_buffer.len = 0#usize)
    (sack_board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row')
    (early_runs : TcpLayerSackInv.RunsInv (runsLaw laws) row'.early row'.recv.next.val
      (min row'.recv.edge.val (row'.recv.next.val +
        (row'.recv_buffer.size.val - row'.recv_buffer.len.val))))
    (owes : row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true))
    (cold : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0)
    (state : row'.state = .Closed := by rfl) (timers : row'.timers = conn.Timers.NONE := by rfl)
    (recv_storage : row'.recv_buffer.storage = row.recv_buffer.storage := by rfl)
    (send_storage : row'.send_buffer.storage = row.send_buffer.storage := by rfl)
    (recv_size : row'.recv_buffer.size = row.recv_buffer.size := by rfl)
    (send_size : row'.send_buffer.size = row.send_buffer.size := by rfl)
    (early : row'.early.rows = row.early.rows := by rfl) (sacked : row'.sacked.rows = row.sacked.rows := by rfl)
    (ack_delay_ms : row'.ack_delay_ms = row.ack_delay_ms := by rfl)
    (settings : row'.settings = row.settings := by rfl) (challenge : row'.challenge = row.challenge := by rfl)
    (keep_alive_ms : row'.keep_alive_ms = row.keep_alive_ms := by rfl)
    (user_timeout_ms : row'.user_timeout_ms = row.user_timeout_ms := by rfl)
    (idle : row'.idle = row.idle := by rfl)
    (flight : row'.flight = TcpEffect.flightCleared row.flight := by rfl)
    (iss : row'.send.iss = row.send.iss := by rfl) (max : row'.send.max = row.send.max := by rfl)
    (initial : row'.send_cold.iw_sent = row.send_cold.iw_sent := by rfl)
    (handoff : row'.retrans.first_handoff = .None := by rfl)
    (orphaned : row.orphaned = true → row'.orphaned = true := by exact id) :
    RowSlotWfWith laws config matched' row' where
  recv_ring := recv_ring
  send_ring := send_ring
  recv_storage := by rw [recv_size]; exact h.recv_storage
  send_storage := by rw [send_size]; exact h.send_storage
  stored := h.stored.kept (by simp only [TcpLayerTopStart.placesOf, recv_storage, send_storage, early, sacked])
    fun gone => ⟨orphaned gone.1, .inr state⟩
  sack_board := sack_board
  early_runs := early_runs
  ack_delay_le := by rw [ack_delay_ms]; exact h.ack_delay_le
  challenge_le := by rw [settings, challenge]; exact h.challenge_le
  keep_alive_ms_ok := by rw [keep_alive_ms]; exact h.keep_alive_ms_ok
  user_timeout_ms_ok := by rw [user_timeout_ms]; exact h.user_timeout_ms_ok
  keep_alive_intvl_ms_ok := by rw [settings]; exact h.keep_alive_intvl_ms_ok
  keep_alive_probes_ok := by rw [settings]; exact h.keep_alive_probes_ok
  idle_off_iff := by rw [idle, keep_alive_ms, user_timeout_ms]; exact h.idle_off_iff
  closed _ := ⟨owes, by rw [timers, conn.Timers.NONE_eq], cold⟩
  listener listens := by rw [state] at listens; cases listens
  connected four := by rw [state] at four; exact four.elim
  flight := by rw [flight]; exact .of_cleared _ _ _ _ _ _
  initial_none := h.initial_none.of_frame iss initial (by rw [max])
  unconnected_empty _ := ⟨empty, handoff⟩
  deferred_first := by rw [handoff]; exact fun put => nomatch put

end TcpLayerTopInv
