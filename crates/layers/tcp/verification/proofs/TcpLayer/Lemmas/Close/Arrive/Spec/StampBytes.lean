import FictionetLayerTcp
import TcpLayer.Effect.Ring.Reset
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Alive.ArmIdle
import TcpLayer.Effect.Alive.UserTimeoutDeadline
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Output.ShiftFor
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Conn.TimersNone

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem start_sending_reset_spec (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hclosed : c.incarnation.state = .Closed) :
    let sl := lwB.view c.recv_buffer.storage
    ∃ shU8 : U8, ∃ cm1 : U8, ∃ cg0 : congestion.Congestion,
      user.Conn.start_sending iR iM eR eM c =
        ok { c with
          incarnation.ack_owed := false,
          incarnation.cold_mask := cm1,
          incarnation.keep_alive_owed := conn.KeepAlive.No,
          incarnation.probes_unanswered := 0#u8,
          incarnation.probe_answered := conn.Answered.No,
          incarnation.last_heard := c.now,
          incarnation.idle_timeout_from := c.now,
          incarnation.keep_alive_from := c.now,
          incarnation.keep_alive_at := seq.FAR,
          incarnation.user_timeout_at := seq.FAR,
          incarnation.agreed := { c.incarnation.agreed with
            send_shift := 0#u8,
            receive_shift := shU8,
            stamps := conn.Stamps.Off,
            scaling := conn.Scaling.Off,
            sack := conn.Sack.Off,
            ecn := conn.Ecn.Off },
          incarnation.timers := conn.Timers.NONE,
          incarnation.send := { c.incarnation.send with
            iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
            window := 0#u64, max_window := 0#u64, taken := 0#u64, edge := seq.CYCLE,
            fin := conn.Fin.None },
          incarnation.recv := { c.incarnation.recv with
            unacknowledged := 0#u8, fin := false },
          early := { c.early with len := 0#usize, dropped := 0#u64 },
          send_buffer := { c.send_buffer with size := Slice.len (lwB.view c.send_buffer.storage), start := 0#usize, len := 0#usize },
          recv_buffer := { c.recv_buffer with size := Slice.len (lwB.view c.recv_buffer.storage), start := 0#usize, len := 0#usize },
          incarnation.congestion := cg0,
          incarnation.rtt := { estimate := none, rto := core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto, backoffs := 0#u8, short_syn_timeout := false },
          incarnation.rtt_config := c.next_rtt_config,
          incarnation.min_rtt_sample := none,
          incarnation.isn := conn.Isn.Due,
          incarnation.ended := none,
          incarnation.soft_error := none,
          incarnation.idle := TcpLayerSettleIdle.idleOf c.settings,
          incarnation.retrans := { c.incarnation.retrans with
            una_since := c.now, retry_since := c.now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
            r1_advised := false, probe_ms := 0#u64, probe_owed := conn.Probe.No,
            negative_advice_owed := false },
          incarnation.karn := conn.KarnRtt.OFF,
          incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
          incarnation.send_cold := conn.SendCold.EMPTY,
          incarnation.has_rx_ack_window := false,
          incarnation.last_rx_ack_window := 0#u16,
          sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
          flight := TcpEffect.flightCleared c.flight,
          incarnation.recv_cold := conn.RecvCold.EMPTY,
          incarnation.cc := { cubic := congestion.Cubic.INITIAL } } ∧
      shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length ∧
      shU8.val ≤ 14 ∧
      (cm1.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      cg0.recovery = .None := by
  intro sl
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hseat0 : seq.CYCLE + core.convert.num.FromU64U32.from 0#u32 = ok seq.CYCLE := by
    have h0v : (core.convert.num.FromU64U32.from 0#u32).val = 0 := rfl
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE)
      (y := core.convert.num.FromU64U32.from 0#u32) (by rw [hmax64, hcyc, h0v]; omega))
    have : z = seq.CYCLE := UScalar.eq_of_val_eq (by omega)
    rwa [this] at hz
  let shU8 : U8 := TcpEffect.shiftForValue (Slice.len sl)
  have hsh_ok : output.shift_for (Slice.len sl) = ok shU8 := TcpEffect.shift_for_eq (Slice.len sl)
  have hsh_le : shU8.val ≤ 14 := by
    rw [TcpEffect.shiftForValue_val]; exact TcpEffect.shiftForGo_le _ 14 0
  have hsh_eq : shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length := by
    have h1 := TcpLayerTopStart.output_shift_for_spec (Slice.len sl) shU8 hsh_ok
    rw [Slice.len_val sl] at h1; exact h1
  have hrtt_new : fictionet_core.rtt.Tcp.new c.next_rtt_config =
      ok { estimate := none, rto := core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; rfl
  obtain ⟨cg0, hcg0, -, -, -, -, hcg0_ry, -⟩ := congestion_opened_ok conn.DEFAULT_MSS_V4 seq.CYCLE congestion.Repair.Partial
    (by rewrite [conn.DEFAULT_MSS_V4_eq]; decide) (Nat.le_refl _) (by omega)
  let c_pre_idle : conn.Conn B E := { c with
    incarnation.ack_owed := false,
    incarnation.cold_mask := c.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED,
    incarnation.keep_alive_owed := conn.KeepAlive.No,
    incarnation.probes_unanswered := 0#u8,
    incarnation.probe_answered := conn.Answered.No,
    incarnation.last_heard := c.now,
    incarnation.idle_timeout_from := c.now,
    incarnation.keep_alive_from := c.now,
    incarnation.agreed := { c.incarnation.agreed with
      send_shift := 0#u8,
      receive_shift := shU8,
      stamps := conn.Stamps.Off,
      scaling := conn.Scaling.Off,
      sack := conn.Sack.Off,
      ecn := conn.Ecn.Off },
    incarnation.timers := conn.Timers.NONE,
    incarnation.send := { c.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := 0#u64, max_window := 0#u64, taken := 0#u64, edge := seq.CYCLE,
      fin := conn.Fin.None },
    incarnation.recv := { c.incarnation.recv with
      unacknowledged := 0#u8, fin := false },
    early := { c.early with len := 0#usize, dropped := 0#u64 },
    send_buffer := { c.send_buffer with size := Slice.len (lwB.view c.send_buffer.storage), start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with size := Slice.len (lwB.view c.recv_buffer.storage), start := 0#usize, len := 0#usize },
    incarnation.congestion := cg0,
    incarnation.rtt := { estimate := none, rto := core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto, backoffs := 0#u8, short_syn_timeout := false },
    incarnation.rtt_config := c.next_rtt_config,
    incarnation.min_rtt_sample := none,
    incarnation.isn := conn.Isn.Due,
    incarnation.ended := none,
    incarnation.soft_error := none,
    incarnation.idle := TcpLayerSettleIdle.idleOf c.settings,
    incarnation.retrans := { c.incarnation.retrans with
      una_since := c.now, retry_since := c.now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
      r1_advised := false, probe_ms := 0#u64, probe_owed := conn.Probe.No,
            negative_advice_owed := false },
    incarnation.karn := conn.KarnRtt.OFF,
    incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
    incarnation.send_cold := conn.SendCold.EMPTY,
    incarnation.has_rx_ack_window := false,
    incarnation.last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
    flight := TcpEffect.flightCleared c.flight,
    incarnation.recv_cold := conn.RecvCold.EMPTY,
    incarnation.cc := { cubic := congestion.Cubic.INITIAL } }
  obtain ⟨idl0, w0, harm0, hidl0v, hw0v⟩ := arm_idle_general_spec iR iM eR eM c_pre_idle
  have hka0 : keepAliveVal c_pre_idle = seq.FAR := by simp [keepAliveVal, TcpEffect.keepAliveAt, TcpEffect.keepAliveDue, TcpEffect.readyFlag, TcpEffect.eligibleFlag, c_pre_idle, hclosed]
  have hut0 : userTimeoutVal c_pre_idle = seq.FAR := by
    unfold userTimeoutVal TcpEffect.userTimeoutAt TcpEffect.inactive
    simp [c_pre_idle, hclosed]
  rw [hka0, hut0] at harm0 hidl0v
  have hidl0_eq : idl0 = seq.FAR := UScalar.eq_of_val_eq (by simpa using hidl0v)
  have hw0_eq : w0 = seq.FAR := UScalar.eq_of_val_eq (by rw [hw0v, hidl0_eq]; simp [c_pre_idle, conn.Timers.NONE_eq])
  rw [hidl0_eq, hw0_eq] at harm0
  have htim_none : ({ conn.Timers.NONE with idle := seq.FAR, wake := seq.FAR } : conn.Timers) = conn.Timers.NONE := by
    simp [conn.Timers.NONE_eq]
  let c_idle := { c_pre_idle with incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR }
  have harm0' : alive.Conn.arm_idle iR iM eR eM c_pre_idle = ok c_idle := by
    rw [harm0]; congr 1; simp only [c_pre_idle, c_idle, htim_none]
  obtain ⟨cm1, hrcm1, hdef1, _⟩ := refresh_cold_mask_spec iR iM eR eM c_idle
  have hseat_ok : ∃ sc', user.Conn.seat_iss iR iM eR eM c 0#u32 =
      ok { c with
        incarnation.send := { c.incarnation.send with iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE },
        incarnation.congestion := { c.incarnation.congestion with recover := seq.CYCLE },
        incarnation.isn := conn.Isn.Seated,
        incarnation.send_cold := sc' } := by
    cases hu : c.incarnation.send_cold.urgent_active
    · exact ⟨c.incarnation.send_cold, (TcpEffect.seat_iss_effect _ _ _ _ c 0#u32 _).mpr (.quiet hseat0 hu)⟩
    · exact ⟨_, (TcpEffect.seat_iss_effect _ _ _ _ c 0#u32 _).mpr (.urgent hseat0 hu (TcpEffect.sub0_eq _ _))⟩
  obtain ⟨sc', hseat_run⟩ := hseat_ok
  have hrun : user.Conn.start_sending iR iM eR eM c = ok { c_idle with incarnation.cold_mask := cm1 } := by
    simp only [TcpEffect.start_sending_eq, TcpEffect.initializedSendRow]
    simp only [TcpEffect.runs_clear_eq, TcpEffect.ring_reset_eq iR iM (lwB.as_ref _), TcpEffect.flight_clear_eq]
    have hsl : lwB.view c.recv_buffer.storage = sl := rfl
    change Std.bind (user.Conn.seat_iss iR iM eR eM c 0#u32) _ = _
    rw [hseat_run]
    simp only [bind_ok]
    rw [TcpEffect.capacity_eq, hsl, bind_ok]
    rw [hsh_ok, bind_ok, hrtt_new, bind_ok, hcg0, bind_ok, lift, bind_ok, lift, bind_ok]
    simp only [TcpLayerSettleIdle.settle_idle_eq, TcpLayerSettleIdle.idleOf]
    by_cases hidle : (c.settings.keep_alive_ms &&& c.settings.user_timeout_ms) = seq.FAR <;>
      simp only [hidle, ↓reduceIte, bind_ok, TcpEffect.start_idle_arm] <;>
      simp only [c_pre_idle, TcpLayerSettleIdle.idleOf, hidle, ↓reduceIte] at harm0' <;>
      rw [harm0', bind_ok, hrcm1]
  have hdef_zero : (cm1.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef1]
    have h1 : (c.incarnation.cold_mask &&& ~~~conn.COLD_DEFERRED).val = c.incarnation.cold_mask.val &&& (~~~conn.COLD_DEFERRED).val :=
      BitVec.toNat_and c.incarnation.cold_mask.bv (~~~conn.COLD_DEFERRED).bv
    have h2 : (~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val = 0 := by
      rewrite [conn.COLD_DEFERRED_eq]; decide
    rw [h1, Nat.and_assoc, h2, Nat.and_zero]
  exact ⟨shU8, cm1, cg0, hrun, hsh_eq, hsh_le, hdef_zero, hcg0_ry⟩

def stampBytes (stamp : Option U32) : U64 :=
  if stamp.isSome then arrive.TIMESTAMPS_LEN else 0#u64

end conn
end TcpLayerTopCloseArriveSpec
