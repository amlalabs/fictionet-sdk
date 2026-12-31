import TcpLayer.Lemmas.Handshake.Opening.IdleAhead
import TcpLayer.Lemmas.Row.Reads.ProbeClockAtIss
import TcpLayer.Lemmas.RowsInvPlus.Timers.TickRowOutReturnListenWithTimingPlus
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TickRowOutCloseWithTiming
import TcpLayer.Lemmas.Timers.Tick.RecordInputs

/-! # The user timeout ends a connection that is opening

`opening_idle_close_tick`: the due tick of a SYN-SENT or SYN-RECEIVED row whose
user timeout has come closes the row, whether its SYN went or the layer below
put it off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusTimers

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpening

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {h : List LayerEv} {slot : Usize} {row : conn.Conn Bf Rn}

/-- A user timeout that has come is one of a SYN that went or waits to go. -/
theorem opening_timeout_waits {now : U64}
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (selected : SlotSome mem s slot row)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (timeout : (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row now) : TcpLayerTopTimersTickRow.SegmentWaits row := by
  have four : HasFourTuple row.state := by rcases opening with is | is <;> rw [is] <;> trivial
  obtain ⟨_, _, matched, _⟩ := ((rows.1.slot_wf slot row selected).connected four).matched
  refine (TcpLayerTopTimersTickRow.undelivered_iff_waits.mp ?_).resolve_right (absurd
    (TcpLayerTopRowReads.probe_ms_zero_of_una_le_iss matched four (by rcases opening with is | is <;> rw [is] <;> nofun)
      (congrArg UScalar.val ((rows.1.syn_una_iss_sync slot row selected four).1 opening)).le))
  rcases timeout with reached | ⟨_, _, _, _, _, _, waits, _⟩
  · exact opening_undelivered rows nb selected opening fun far => by
      rw [far] at reached
      exact Nat.lt_irrefl _ reached.2
  · exact waits

theorem opening_idle_close_tick
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInvPlus mem laws config key cookieKey deviceMtu s cs l)
    (nb : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (selected : SlotSome mem s slot row)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (wake : row.timers.wake.val ≤ s.clock.val ∧ row.timers.wake.val < seq.FAR.val)
    (timeout : (row.user_timeout_at.val ≤ s.clock.val ∧ row.user_timeout_at.val < seq.FAR.val) ∨
      TcpLayerTopTimersTickRow.idleUtAtFar row s.clock) :
    ∃ after current events cs',
      Tcp.tick_row_for_take mem s slot s.clock = ok (true, after) ∧
      TcpLayerTopTimersTickRelOut.TickFrame mem s after slot ∧
      SlotSome mem after slot current ∧ current.state = .Closed ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ events) h ∧
      HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ events)) cs' (tcpCookieTags cookieKey) ∧
      RowsInvPlus mem laws config key cookieKey deviceMtu after cs' (l ++ events) ∧
      NotBeforeInv deviceMtu mem laws after cs' (l ++ events) ∧
      DueInv deviceMtu mem laws after cs' (l ++ events) ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At s.clock.val events ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l events
        s.clock.val s.clock.val := by
  have other {state : conn.State} (sent : state ≠ .SynSent) (received : state ≠ .SynReceived) :
      row.state ≠ state :=
    fun same => opening.elim (fun is => sent (same.symm.trans is)) (fun is => received (same.symm.trans is))
  have four : HasFourTuple row.state := by rcases opening with is | is <;> rw [is] <;> trivial
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs rel.clock_inv rel.host_queue rows.1 nb due selected
  obtain ⟨_, _, closed, after, _, _, tick, _⟩ :=
    TcpLayerTopTimersTickRelCalm.tick_row_for_take_due_exists s s.clock inv selected (.inl wake)
  have closes := TcpLayerTopTimersTickCloseIdle.tick_row_out_close_with_timing reads rows.1 nb due rel rfl
    selected (.inr (.inr ⟨wake, fun tw => other (state := .TimeWait) nofun nofun tw.1,
      TcpEffect.not_fin_wait_2_due_of_state (other (state := .FinWait2) nofun nofun), .inl timeout,
      fun _ last => TcpLayerTopTimersTickRecordInputs.waitsAgree_of_rowsInvPlus reads rows selected four last⟩)) tick
  obtain rfl := closes.1
  obtain ⟨out, events, kept, atNow, _, cs', reads', rows', nb', due', _, onTime⟩ :=
    tick_row_out_close_with_timing_plus selected closes rows.2
  obtain ⟨_, _, _, _, frame, _, current, currentSlot, closedIff, _⟩ := out
  exact ⟨after, current, events, cs', tick, frame, currentSlot, closedIff.mp rfl,
    ⟨kept.kept, kept.clock_inv, kept.host_queue, ⟨cs', reads', rows', nb', due'⟩, kept.only_logged, kept.opened⟩,
    reads', rows', nb', due', atNow, onTime⟩

end TcpLayerTopHandshakeOpening
