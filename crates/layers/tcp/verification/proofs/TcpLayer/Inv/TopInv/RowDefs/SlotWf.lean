import TcpLayer.Inv.TopInv.RowDefs.PlacesOf
import TcpLayer.Inv.TopInv.RowDefs.SendEnds
import TcpLayer.Inv.TopInv.RowDefs.RowMatchesInc
import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf
import TcpLayer.Inv.TopInv.RowDefs.InitialNone
import TcpLayer.Inv.TopInv.RowDefs.DeferredFirst
import TcpLayer.Inv.TopInv.RowDefs.UnconnectedEmpty

/-! # Slot well-formedness: `RowSlotWfWith`, its frame and `RowSlotWf` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- The facts every slot with a four-tuple carries, with `matched` the clause
that ties the row to its incarnation (`ConnectedRowWf` states it as "the slot's
last record is some `inc` the row matches"; `ProcRowOk` names `inc'`). -/
structure ConnectedRowWfWith
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (matched : Prop) (row : conn.Conn Bf Rn) : Prop where
  iss_min : seq.CYCLE.val ≤ row.send.iss.val
  iss_le_una : row.send.iss.val ≤ row.send.una.val
  una_le_next : row.send.una.val ≤ row.send.next.val
  next_le_max : row.send.next.val ≤ row.send.max.val
  max_lt_limit : row.send.max.val < seq.LIMIT.val
  /-- Room for the outstanding octets, FIN and ISN within the sequence space. -/
  send_room : row.send.max.val - row.send.una.val + finRoom row.send.fin ≤ 1073741826 ∧
    sendEnd row + 3 + isnRoom row ≤ seq.LIMIT.val
  send_window_limit : row.send.window.val ≤ 1073741824
  max_window_limit : row.send.max_window.val ≤ 1073725440
  send_shift_le : row.agreed.send_shift.val ≤ 14
  receive_shift_le : row.agreed.receive_shift.val ≤ 14
  irs_min : seq.CYCLE.val ≤ row.recv.irs.val
  irs_le_next : row.recv.irs.val ≤ row.recv.next.val
  next_le_edge : row.recv.next.val ≤ row.recv.edge.val
  window_limit : row.recv.edge.val - row.recv.next.val ≤ 1073741824
  window_fits_shift : row.recv.edge.val - row.recv.next.val ≤ 65535 * 2 ^ row.agreed.receive_shift.val
  edge_lt_limit : row.recv.edge.val < seq.LIMIT.val - 1
  config_valid : (RttProofs.config row.rtt_config).Valid
  estimate_bounded : (RttProofs.tcp row.rtt).Bounded
  rto_min : 1000 ≤ row.rtt.rto.val
  rto_max : row.rtt.rto.val ≤ 60000
  keep_alive_from : row.keep_alive_from.val ≤ row.now.val
  una_since : row.retrans.una_since.val ≤ row.now.val
  retry_since : row.retrans.retry_since.val ≤ row.now.val
  last_heard : row.last_heard.val ≤ row.now.val
  tx_checksum_mtu : TxChecksumAndMtuOk row
  congestion_wf : CongestionWf row.congestion row.cc.cubic
  /-- A sent FIN sits right after the send buffer's text, or the buffer is empty once it is acknowledged. -/
  fin_sent : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
    (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
    (at'.val < row.send.una.val → row.send_buffer.len.val = 0)
  window_storage : row.recv.edge.val - row.recv.next.val ≤
    row.recv_buffer.size.val - row.recv_buffer.len.val
  probe_since : row.retrans.probe_since = seq.FAR ∨ row.retrans.probe_since.val ≤ row.now.val
  matched : matched

/-- The well-formedness of one slot's row, with `matched` as in `ConnectedRowWfWith`. -/
structure RowSlotWfWith
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : RowPlaces)
    (matched : Prop) (row : conn.Conn Bf Rn) : Prop where
  recv_ring : RingSized row.recv_buffer
  send_ring : RingSized row.send_buffer
  recv_storage : row.recv_buffer.size.val = config.receive_bytes.val
  send_storage : row.send_buffer.size.val = config.send_bytes.val
  stored : Stored laws config row
  sack_board : TcpLayerSackInv.SackBoardInv (runsLaw laws) row
  early_runs : TcpLayerSackInv.RunsInv (runsLaw laws) row.early row.recv.next.val
    (min row.recv.edge.val
      (row.recv.next.val +
        (row.recv_buffer.size.val - row.recv_buffer.len.val)))
  ack_delay_le : row.ack_delay_ms.val ≤ 200
  challenge_le : row.challenge.count.val ≤ row.settings.challenge_limit.val
  keep_alive_ms_ok : row.keep_alive_ms = seq.FAR ∨
    (1 ≤ row.keep_alive_ms.val ∧ row.keep_alive_ms.val ≤ seq.FAR.val / 4)
  user_timeout_ms_ok : row.user_timeout_ms = seq.FAR ∨
    (1 ≤ row.user_timeout_ms.val ∧ row.user_timeout_ms.val ≤ seq.FAR.val / 4)
  keep_alive_intvl_ms_ok : 1 ≤ row.settings.keep_alive_intvl_ms.val ∧
    row.settings.keep_alive_intvl_ms.val ≤ seq.FAR.val / 4
  keep_alive_probes_ok : 2 ≤ row.settings.keep_alive_probes.val ∧
    row.settings.keep_alive_probes.val ≤ 127
  idle_off_iff : row.idle = conn.Idle.Off ↔
    (row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR)
  closed : row.state = .Closed →
    row.owes = (match row.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
    row.timers.wake = seq.FAR ∧
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  listener : row.state = .Listen → row.timers.wake = seq.FAR ∧ matched
  connected : HasFourTuple row.state → ConnectedRowWfWith laws matched row
  /-- The flight table, in every state. A step that keeps the table, the
  send positions and the send buffer leaves this clause to its default. -/
  flight : FlightSlotWf (runsLaw laws) row.flight row.send.iss row.send.una row.send.max
    row.send_buffer.len := by flight_kept
  /-- No segment of the initial window is counted before text goes. A step that keeps the send positions and
  the count leaves this clause to its default. -/
  initial_none : InitialNone row.send.iss row.send.max row.send_cold.iw_sent := by initial_kept
  /-- A row in LISTEN or in CLOSED holds no text and no segment put off. A step that keeps the state, the length
  of the send buffer and the note, or leaves the row in another state, leaves this clause to its default. -/
  unconnected_empty : UnconnectedEmpty row.state row.send_buffer.len row.retrans.first_handoff := by
    unconnected_empty_kept
  /-- A first segment put off by the layer below leaves nothing in flight. A step that keeps the send positions
  and the note leaves this clause to its default. -/
  deferred_first : DeferredFirst row.retrans.first_handoff row.send.una row.send.max := by deferred_first_kept

variable {M Bf Rn Rw Ow : Type}

/-- Frame lemma: a step that keeps the buffers, run tables, send and receive
records and the settings a slot's invariant reads keeps `RowSlotWfWith`; the
step states only the closed, listener and connected clauses of the new row. -/
theorem RowSlotWfWith.frame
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
    (flight : row'.flight = row.flight := by rfl)
    (initial : row'.send_cold.iw_sent = row.send_cold.iw_sent := by rfl)
    (ends : ¬ HasFourTuple row'.state → ¬ HasFourTuple row.state := by exact id)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff := by rfl)
    (letGo : LetGo row → LetGo row' := by exact id) :
    RowSlotWfWith laws config matched' row' where
  deferred_first := by rw [handoff, send]; exact h.deferred_first
  unconnected_empty := h.unconnected_empty.of_frame ends (by rw [send_buffer]) handoff
  initial_none := h.initial_none.of_frame (by rw [send]) initial (by rw [send])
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
  flight := by rw [flight, send, send_buffer]; exact h.flight

section stored

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : RowPlaces} {matched : Prop}
  {row : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row)
  (held : ¬ LetGo row := by not_let_go)
include h held

/-! The memory of a slot's row that is not let go. -/

theorem RowSlotWfWith.recv_wf : RingWf (bufLaw laws) row.recv_buffer :=
  ⟨h.recv_ring, by rw [h.recv_storage, ← h.stored.held held]; exact (Slice.len_val _).symm⟩

theorem RowSlotWfWith.send_wf : RingWf (bufLaw laws) row.send_buffer :=
  ⟨h.send_ring, by rw [h.send_storage, ← h.stored.held held]; exact (Slice.len_val _).symm⟩

theorem RowSlotWfWith.early_rows : ((runsLaw laws).view row.early.rows).length = config.early_runs.val := by
  rw [← h.stored.held held]; exact (Slice.len_val _).symm

theorem RowSlotWfWith.sacked_rows : ((runsLaw laws).view row.sacked.rows).length = config.runs.val := by
  rw [← h.stored.held held]; exact (Slice.len_val _).symm

end stored

/-- A row whose rings lie on their storages has memory of the size `places` when its numbers and its tables do. -/
theorem placesOf_of_rings {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {places : RowPlaces}
    {row : conn.Conn Bf Rn} (recv : RingWf (bufLaw laws) row.recv_buffer) (send : RingWf (bufLaw laws) row.send_buffer)
    (receive_bytes : row.recv_buffer.size.val = places.receive_bytes.val)
    (send_bytes : row.send_buffer.size.val = places.send_bytes.val)
    (early_runs : ((runsLaw laws).view row.early.rows).length = places.early_runs.val)
    (runs : ((runsLaw laws).view row.sacked.rows).length = places.runs.val) :
    TcpLayerTopStart.placesOf laws row = places := by
  have len {α : Type} {octets : Slice α} {size : Usize} (is : octets.length = size.val) : Slice.len octets = size :=
    UScalar.eq_of_val_eq ((Slice.len_val _).trans is)
  simp only [TcpLayerTopStart.placesOf, len (recv.stored.trans receive_bytes), len (send.stored.trans send_bytes),
    len early_runs, len runs]

/-- A row whose rings lie on their storages is stored at the size of its numbers and its tables. -/
theorem Stored.of_rings {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {places : RowPlaces}
    {row : conn.Conn Bf Rn} (recv : RingWf (bufLaw laws) row.recv_buffer) (send : RingWf (bufLaw laws) row.send_buffer)
    (receive_bytes : row.recv_buffer.size.val = places.receive_bytes.val)
    (send_bytes : row.send_buffer.size.val = places.send_bytes.val)
    (early_runs : ((runsLaw laws).view row.early.rows).length = places.early_runs.val)
    (runs : ((runsLaw laws).view row.sacked.rows).length = places.runs.val) : Stored laws places row :=
  have same := placesOf_of_rings recv send receive_bytes send_bytes early_runs runs
  ⟨same ▸ ⟨receive_bytes ▸ recv.sized.1, send_bytes ▸ send.sized.1⟩, fun _ => same⟩

/-- The flight table of a slot's row as the planner's premise. -/
theorem RowSlotWfWith.planning
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : RowPlaces}
    {matched : Prop} {row : conn.Conn Bf Rn} (h : RowSlotWfWith laws config matched row) :
    PlanningFlightWf (runsLaw laws) row :=
  h.flight.planning

/-- `matched` for a slot whose last record is `last`: it is some `inc` the row
matches, and the row's generation is positive. -/
abbrev LastIncMatched (deviceMtu : Aeneas.Std.U32)
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  ∃ inc, last = some inc ∧
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc ∧
    row.generation.val > 0

abbrev RowSlotWf (deviceMtu : Aeneas.Std.U32)
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem) (config : RowPlaces)
    (last : Option (Inc Msg)) (l : List (CallsEv Msg)) (nm : Nat)
    (row : conn.Conn Bf Rn) : Prop :=
  RowSlotWfWith laws config (LastIncMatched deviceMtu laws last l nm row) row

end TcpLayerTopInv
