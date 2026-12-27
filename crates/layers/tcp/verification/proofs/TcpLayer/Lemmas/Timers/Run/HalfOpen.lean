import TcpLayer.Effect.Alive.EndHalfOpen
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.RowsInvPlus.Prepare.Tick.Due
import TcpLayer.Lemmas.Timers.Tick.Close.Idle.TimedOut
import TcpLayer.Lemmas.Timers.Tick.RecordInputs

/-! # A half-open connection ends at its user timeout while the device takes no frame

The rules allow the end once the SYN,ACK was due again (`retransmissionTimeouts`), whether or not it could go. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopTimersTickHost
open TcpLayerTickRowForTake TcpLayerTopTimersTickRecordInputs

set_option autoImplicit false

namespace TcpLayerTimersRun

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

/-- The row a user timeout closes. -/
abbrev timedOut (row : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  TcpLayerTopCloseSpec.closedRow (TcpEffect.timedOutRow row .UserTimeout
    { row.send_buffer with start := 0#usize, len := 0#usize }
    { row.early with len := 0#usize, dropped := 0#u64 }
    { row.sacked with len := 0#usize, dropped := 0#u64 })

theorem delete_timed_out_run (row : conn.Conn Bf Rn) :
    alive.Conn.delete_timed_out mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row .UserTimeout =
      ok (timedOut row) :=
  (TcpEffect.delete_timed_out_effect _ _ _ _ row .UserTimeout _).mpr
    ⟨_, _, _, TcpEffect.ring_clear_eq .., TcpEffect.runs_clear_eq .., TcpEffect.runs_clear_eq ..,
      TcpLayerTopCloseSpec.close_row_spec ..⟩

/-- The end keeps the invariant, with the close and its report in the log. -/
theorem half_open_ended (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) {at_ : Usize}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} (slot : SlotSome mem s at_ row)
    (readMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (over : TcpEffect.halfOpenOver row s.clock = true) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu
        (raiseFlags (timedOut row) { s with rows := back (some (timedOut row)) }) (l ++ es) h ∧
      r.At s.clock.val es ∧ OnTime r l es s.clock.val s.clock.val := by
  intro r
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  obtain ⟨halfOpen, on, resent, waiting, waited⟩ := (TcpEffect.halfOpenOver_iff row s.clock).mp over
  have received : row.state = .SynReceived := ((TcpEffect.halfOpenPassive_iff row).mp halfOpen).1
  have four : HasFourTuple row.state := by rw [received]; trivial
  have inv := TcpLayerTopTimersTickSlot.slotInv_of_invs H.clock_inv H.host_queue rows.1 notBefore due slot
  obtain ⟨issUna, -⟩ := TcpLayerTopTimersTickCloseRow.tick_premises inv four
  have una := (rows.1.syn_una_iss_sync at_ row slot four).1 (.inr received)
  have waits := fun inc last => waitsAgree_of_rowsInvPlus (inc := inc) reads rows slot four last
  have reached : (TcpEffect.undeliveredSince row).val + row.settings.user_timeout_ms.val ≤ s.clock.val := by
    have since := (inv.slot_wf.connected four).retry_since
    have nowLe := H.clock_inv.row_now_le at_ row slot
    rw [TcpEffect.undeliveredSince_of_syn una]
    change row.incarnation.retrans.retry_since.val ≤ row.now.val at since
    omega
  have h0 : ¬ row.now.val < (0#u64).val := Nat.not_lt_zero _
  obtain ⟨es, rel, atNow, -, -, -, -, -, cs', reads', rows', notBefore', due', kept, onTime⟩ :=
    TcpLayerTopTimersTickCloseIdle.timed_out_rel_with_timing (row1 := timedOut row) (bumped := 0#u64)
      H.toRel reads rows.1 notBefore due rfl slot readMut four
      (by rw [ite_eq_left waiting, ite_eq_right h0])
      (H.clock_inv.row_now_le at_ row slot) fun inc last matched unanswered relisten => by
        have open_ : row.state ≠ .TimeWait := by rw [received]; nofun
        rw [ite_eq_left waiting]
        exact TcpLayerTopTimersTickBridges.user_timeout_waited_rfc s.clock matched on four open_
          (fun answered => absurd answered.2.2 (by rw [una]; exact lt_irrefl _)) (fun first => resent first.2)
          waiting (inv.slot_wf.user_timeout_ms_ok.resolve_left on).1 reached (issUna four) (unanswered open_) relisten (waits inc last)
  have written := slotUpdate_raise (laws := laws) (row1 := timedOut row) readMut
  have records := recordsInv_gone rows.2 written.count written.other slot written.at_row (fun live => live) kept.off
    fun _ => kept.ends _ (TcpLayerTopTimersTickRelOut.slotSome_of_slotUpdate written slot)
  exact ⟨es, ⟨rel.kept, rel.clock_inv, rel.host_queue, ⟨cs', reads', ⟨rows', records⟩, notBefore', due'⟩,
    rel.only_logged, rel.opened⟩, atNow, onTime⟩

end TcpLayerTimersRun
