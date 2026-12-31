import TcpLayer.Effect.Alive.IdleDue
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpLayer.Lemmas.Timers.Tick.Close.R2.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Records
import TcpLayer.Lemmas.Timers.Tick.Close.Rel.TickCloseRelWithTiming
import TcpLayer.Lemmas.Timers.Tick.Close.Row
import TcpLayer.Lemmas.Timers.Tick.Close.Slot

/-! # The row a closed window's probes end at R2

`probeClosed`: the row after the timeout that reaches R2 (RFC 9293 section 3.8.3). The
timeout is counted and R1 advised, then the row is closed with the report `Aborted` and its
buffers cleared. `slotInv_probeClosed`: a slot stays well formed with it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickCloseRecords (ClosedKeeps)
open TcpLayerTopTimersTickCloseRow TcpLayerTopTimersTickCloseSlot
open TcpLayerTopTimersTickCloseR2Row (coldMaskSound_r2_cleared)
open TcpLayerTopTimersTickSlot (SlotInv)
open TcpLayerRetransmitTimeout

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {Bf Rn : Type}

/-- The row the timeout hands to `close_row`: counted, advised and reported `Aborted`, its
buffers empty. -/
abbrev probeAborted (row : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  aborted (advised row) { row.send_buffer with start := 0#usize, len := 0#usize }
    { row.early with len := 0#usize, dropped := 0#u64 }
    { row.sacked with len := 0#usize, dropped := 0#u64 }

/-- The row a timeout that reaches R2 leaves. -/
abbrev probeClosed (row : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  { probeAborted row with
    incarnation := { (probeAborted row).incarnation with
      state := conn.State.Closed
      ack_owed := false
      keep_alive_owed := conn.KeepAlive.No
      cold_mask := (probeAborted row).incarnation.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)
      timers := conn.Timers.NONE
      send := { (probeAborted row).incarnation.send with fin := conn.Fin.None }
      tw_at_far := false
      wait_v6 := 0#u128
      keep_alive_at := seq.FAR
      user_timeout_at := seq.FAR
      retrans := { (probeAborted row).incarnation.retrans with
        first_handoff := conn.FirstHandoff.None } }
    owes := TcpEffect.closeRowOwes row.reset
    changed := true
    flight := TcpEffect.flightCleared row.flight
    reopen := { from_tw := false, prev_max := seq.CYCLE } }

/-- A timeout that ends a row out of SYN-RECEIVED leaves `probeClosed`, at the row's R2. -/
theorem probeClosed_of_run {iR : core.convert.AsRef Bf (Slice U8)}
    {iM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {row out : conn.Conn Bf Rn} {now : U64}
    (notReceived : row.state ≠ .SynReceived)
    (run : TimeoutCountedRun iR iM eR eM row now true out) :
    out = probeClosed row ∧ ∃ el, seq.sub0 now (since row) = ok el ∧ r2Due row el = true := by
  cases run with
  | listen elapsed r2 received => exact absurd received notReceived
  | close elapsed r2 stays notBack sendClear earlyClear sackedClear closeRow =>
    rw [TcpEffect.ring_clear_eq] at sendClear
    rw [TcpEffect.runs_clear_eq] at earlyClear sackedClear
    obtain rfl := Library.ok_inj sendClear
    obtain rfl := Library.ok_inj earlyClear
    obtain rfl := Library.ok_inj sackedClear
    rw [TcpEffect.close_row_eq] at closeRow
    exact ⟨(Library.ok_inj closeRow).symm, _, elapsed, r2⟩

/-- Reaching R2 is reaching R1. -/
theorem r1Reached_of_r2Due {row : conn.Conn Bf Rn} {el : U64} (r2 : r2Due row el = true) :
    r1Reached row = true := by
  unfold r2Due at r2
  unfold r1Reached
  simp only [Bool.and_eq_true, decide_eq_true_eq] at r2 ⊢
  exact ⟨⟨r2.1.1.1.1, le_of_lt r2.1.1.1.2⟩, r2.2⟩

/-- The first report of R1, which the timeout that reaches R2 may still owe. -/
def freshR1 (row : conn.Conn Bf Rn) : Bool :=
  firstR1 row && TcpLayerRetransmitTimeout.reportsOn row

theorem probeClosed_reports (row : conn.Conn Bf Rn) :
    (probeClosed row).reports.close = .Aborted ∧ (probeClosed row).reports.pending = true ∧
    (probeClosed row).reports.urgent = row.reports.urgent ∧
    (probeClosed row).reports.urgent_remaining = row.reports.urgent_remaining ∧
    (probeClosed row).reports.icmp = row.reports.icmp ∧
    (probeClosed row).reports.abandoned = row.reports.abandoned ∧
    (probeClosed row).reports.r1 = (row.reports.r1 || freshR1 row) := by
  refine ⟨rfl, rfl, ?_⟩
  change (r1Reports row).urgent = _ ∧ (r1Reports row).urgent_remaining = _ ∧
    (r1Reports row).icmp = _ ∧ (r1Reports row).abandoned = _ ∧ (r1Reports row).r1 = _
  unfold r1Reports freshR1
  cases firstR1 row && TcpLayerRetransmitTimeout.reportsOn row <;> simp

theorem probeClosed_keeps (row : conn.Conn Bf Rn) : ClosedKeeps row (probeClosed row) .timeout :=
  ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem coldMaskSound_probeClosed {row : conn.Conn Bf Rn} (sound : ColdMaskSound row)
    (r1 : r1Reached row = true) : ColdMaskSound (probeClosed row) := by
  refine coldMaskSound_r2_cleared sound (~~~(conn.COLD_DEFERRED ||| conn.COLD_IW))
    (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_TX_eq]; decide)
    (by rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_RX_eq]; decide) ?_ ?_ ?_
  · change coldMask row &&& _ = _
    unfold coldMask firstR1
    rw [r1]
    change _ = (if row.incarnation.retrans.r1_advised then _ else _) &&& _
    cases row.incarnation.retrans.r1_advised <;> rfl
  · exact fun cold => coldTx_mono cold fun clear => { clear with window := fun _ => .inl rfl, early := rfl, sacked := rfl }
  · intro told cold
    have same : (probeClosed row).retrans.r1_advised = row.retrans.r1_advised := by
      change (r1Reached row || row.incarnation.retrans.r1_advised) = row.incarnation.retrans.r1_advised
      rw [show row.incarnation.retrans.r1_advised = true from told, Bool.or_true]
    exact coldRx_close_row cold rfl rfl (Nat.zero_le _) rfl same rfl rfl rfl rfl

section
variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : RowPlaces} {key : Std.Array U8 32#usize}

theorem slotInv_probeClosed {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (slot : SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state) (r1 : r1Reached row = true) :
    SlotInv laws config key cookieKey deviceMtu cs' l' clk true true i (probeClosed row) := by
  exact slotInv_closed (row0 := row) (row1 := probeClosed row) slot four rfl slot.row_now_le
    (fun no => by cases no) (fun no => by cases no) (coldMaskSound_probeClosed slot.cold_mask_sound r1)
    rfl rfl rfl rfl slot.slot_wf.recv_ring (ringWf_cleared slot.slot_wf.send_ring)
    (runsInv_cleared _ _ _ _) (runsInv_cleared _ _ _ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (TcpLayerTopCloseHelpers.coldMask_clear_deferred_iw _).1 rfl rfl rfl rfl rfl rfl
    (hflight := rfl)

end

end TcpLayerTopTimersTickProbe
