import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # Phase 4 (`TcpLayerTopTimersTickCloseRow`): row facts for the closing ticks

Facts about the row a closing branch of `Conn::tick` leaves, shared by the TIME-WAIT,
user-timeout and R2 closes:

* `tick_premises`: the premises of `TcpLayerTopTimersTickRto.output_tick_spec`, read
  off the slot facts of a row with a four-tuple;
* `bumped_le`: the row clock `Conn::tick` moves to is at most the host clock;
* `coldTx_close_row`, `coldRx_close_row`: the cold conditions of the closed row are
  covered by those of the row before (so the cold mask, with only the deferral bit
  cleared, stays sound);
* `ringWf_cleared`, `runsInv_cleared`: the cleared buffers and run tables are
  well formed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot

set_option autoImplicit false

namespace TcpLayerTopTimersTickCloseRow

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The premises of `output_tick_spec` for a row with a four-tuple, read off its slot
facts. -/
theorem tick_premises {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (h : SlotInv laws config key cs l clk ro ao i row)
    (hft : HasFourTuple row.state) :
    (HasFourTuple row.state → row.send.iss.val ≤ row.send.una.val) ∧
    row.send.una.val ≤ row.send.max.val ∧
    row.send.max.val - row.send.una.val ≤ 1073741826 ∧
    row.congestion.mss.val ≤ 65535 ∧
    row.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64,
                       minimum := 1000#u64, maximum := some 60000#u64 } ∧
    (RttProofs.config row.rtt_config).Valid ∧
    (RttProofs.tcp row.rtt).Bounded ∧
    1000 ≤ row.rtt.rto.val ∧ row.rtt.rto.val ≤ 60000 ∧
    (row.timers.idle.val = min row.keep_alive_at.val row.user_timeout_at.val ∧
      (row.idle = conn.Idle.Off →
        row.keep_alive_at = seq.FAR ∧ row.user_timeout_at = seq.FAR) ∧
      (row.idle = conn.Idle.On →
        row.keep_alive_at.val = keepAliveDeadline row ∧
        row.user_timeout_at.val = userTimeoutDeadline row)) := by
  have hfr := h.slot_wf.connected
  obtain ⟨_, a2, a3, a4, _, a6, _, _, _, _, _, _, _, _, _, _, a17, a18, a19, a20, _, _, _, _,
    _, a26, _⟩ := hfr hft
  obtain ⟨e1, _, e3, e4, -⟩ := h.idle_deadlines_exact
  exact ⟨fun _ => a2, by omega, (span_of_room a6), a26.1, h.rtt_min_floor.2, a17, a18, a19, a20,
    e1, fun hoff => ⟨(e3 hoff).1, (e3 hoff).2.1⟩, e4⟩

end

/-- The bumped row clock is at most the host clock. -/
theorem bumped_le {Bf Rn : Type} {row : conn.Conn Bf Rn} {now clk : U64} (hnow : clk = now)
    (hle : row.now.val ≤ clk.val) :
    (if row.now.val < now.val then now else row.now).val ≤ clk.val := by
  subst hnow; split <;> omega

/-- `coldTx` of a row closed by `close_row` (state CLOSED, the early runs possibly
cleared, all else as before) is covered by `coldTx` of the row. -/
theorem coldTx_close_row {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    (h : coldTx row1 = true) (hst : row1.state = .Closed)
    (e1 : row1.tos = row.tos) (e2 : row1.hop_limit = row.hop_limit) (e3 : row1.ecn = row.ecn)
    (e4 : row1.agreed = row.agreed) (e5 : row1.send_cold = row.send_cold)
    (e6 : row1.congestion = row.congestion)
    (e7 : row1.early.len.val ≤ row.early.len.val) (e8 : row1.settings.algorithm = row.settings.algorithm) :
    coldTx row = true := by
  unfold coldTx at h ⊢
  rw [e1, e2, e3, e4, e5, e6, e8, hst] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true, false_and, or_false,
    decide_eq_true_eq] at h ⊢
  have : 0 < row1.early.len.val → 0 < row.early.len.val := fun h0 => by omega
  tauto

/-- `coldRx` of a row closed by `close_row` (SACK runs possibly cleared, the reopen
state reset) is covered by `coldRx` of the row. -/
theorem coldRx_close_row {Bf Rn : Type} {row row1 : conn.Conn Bf Rn}
    (h : coldRx row1 = true)
    (e1 : row1.send_cold = row.send_cold) (e2 : row1.congestion = row.congestion)
    (e3 : row1.sacked.len.val ≤ row.sacked.len.val)
    (e4 : row1.reopen.from_tw = false)
    (e5 : row1.retrans.r1_advised = row.retrans.r1_advised) (e6 : row1.ecn = row.ecn)
    (e7 : row1.agreed = row.agreed) (e8 : row1.settings.algorithm = row.settings.algorithm)
    (e9 : row1.recv_cold = row.recv_cold) :
    coldRx row = true := by
  unfold coldRx at h ⊢
  rw [e1, e2, e4, e5, e6, e7, e8, e9] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true, or_false] at h ⊢
  have : 0 < row1.sacked.len.val → 0 < row.sacked.len.val := fun h0 => by omega
  tauto

/-- A ring emptied in place is well formed. -/
theorem ringWf_cleared {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {lw : PoolProofs.Lawful bR bM} {r : ring.Ring B} (hwf : RingWf lw r) :
    RingWf lw { r with start := 0#usize, len := 0#usize } :=
  (TcpLayerTopTimersTickRow.ring_clear_spec bR bM lw r hwf).2

/-- A run table emptied in place meets `RunsInv` for any bounds. -/
theorem runsInv_cleared {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize, dropped := 0#u64 } lo hi :=
  (TcpLayerTopTimersTickRow.runs_clear_spec eR eM lw r lo hi).2

end TcpLayerTopTimersTickCloseRow
