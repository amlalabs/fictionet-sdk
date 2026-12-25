import FictionetLayerTcp.Groups.conn_TCP_FIN_TIMEOUT_MAX_MS
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Conn.RtoMs
import TcpLayer.Effect.Conn.TimersSettle
import TcpLayer.Effect.Seq.FullLimit
import TcpLayer.Effect.Seq.Max64
import Library
import FictionetLayerTcp.Groups.alive_Conn_set_fin_timeout

/-! The orphan deadline that arms on entry to FIN-WAIT-2. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether a connection state is `FinWait2`. -/
def finWait2State : conn.State → Bool
  | .FinWait2 => true
  | _ => false

theorem fin_wait_2_state_step_eq (state : conn.State) :
    (match state with
      | .Closed => ok (conn.State.Closed, false)
      | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false)
      | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, false)
      | .FinWait1 => ok (conn.State.FinWait1, false)
      | .FinWait2 => ok (conn.State.FinWait2, true)
      | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false)
      | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) =
      ok (state, finWait2State state) := by
  cases state <;> rfl

/-- The full configured delay, with a floor of three and a half retransmission intervals. -/
def finWait2Delay (timeout rto : U64) : U64 :=
  fullLimit (greater timeout (UScalar.ofNatCore
    (min (3 * rto.val + (rto.val - rto.val / 2)) U64.max) (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by rw [U64.max_eq]; decide))))

/-- The exact timer update, including the resulting wake time. -/
def armedFinWait2 (row : conn.Conn B E) : conn.Conn B E :=
  if row.orphaned then
    let delay := finWait2Delay row.settings.fin_timeout_ms (rtoMs row)
    let timers := { row.incarnation.timers with
      time_wait := core.num.U64.saturating_add row.now delay }
    { row with incarnation := { row.incarnation with
      timers := { timers with wake := wakeOf timers }
      tw_at_far := decide (row.now.val + delay.val = seq.FAR.val) } }
  else row

/-- Arming changes only the closing deadline, the wake, and the final-clock flag. -/
theorem armedFinWait2_row_shape (row : conn.Conn B E) :
    ∃ timers marker, armedFinWait2 row =
      { row with incarnation.timers := timers, incarnation.tw_at_far := marker } := by
  unfold armedFinWait2
  split <;> exact ⟨_, _, rfl⟩

theorem arm_fin_wait_2_eq (row : conn.Conn B E) :
    alive.Conn.arm_fin_wait_2 iR iM eR eM row = ok (armedFinWait2 row) := by
  unfold alive.Conn.arm_fin_wait_2 armedFinWait2
  cases owned : row.orphaned with
  | false => rfl
  | true =>
    simp only [↓reduceIte, rto_ms_eq, bind_ok, lift]
    let rto := rtoMs row
    obtain ⟨half, half_run, half_val⟩ := UScalar.div_spec rto (y := 2#u64) (by decide)
    have half_value : half.val = rto.val / 2 := half_val
    have fits : half.val ≤ rto.val := by omega
    obtain ⟨tail, tail_run, tail_val, _⟩ :=
      Library.ok_of_spec (UScalar.sub_spec (x := rto) (y := half) fits)
    have floor : core.num.U64.saturating_add
          (core.num.U64.saturating_add (core.num.U64.saturating_add rto rto) rto) tail =
        UScalar.ofNatCore (min (3 * rto.val + (rto.val - rto.val / 2)) U64.max)
          (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by rw [U64.max_eq]; decide)) := by
      apply UScalar.eq_of_val_eq
      simp only [Library.u64_saturating_add_val, UScalar.ofNatCore_val_eq, tail_val, half_value]
      omega
    rw [half_run, bind_ok, tail_run, bind_ok]
    rw [floor, max64_eq, bind_ok, full_limit_eq, bind_ok]
    have within : row.now.val ≤ seq.FAR.val := by
      rw [seq.FAR_val_max]
      scalar_tac
    obtain ⟨remaining, subtract, remaining_val, _⟩ := Library.ok_of_spec
      (UScalar.sub_spec (x := seq.FAR) (y := row.now) within)
    let delay := finWait2Delay row.settings.fin_timeout_ms rto
    have exactAnchor : decide (delay = remaining) =
        decide (row.now.val + delay.val = seq.FAR.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro equal
        have value := congrArg UScalar.val equal
        omega
      · intro equal
        apply UScalar.eq_of_val_eq
        omega
    rw [subtract, bind_ok, settle_eq, bind_ok]
    change ok { row with orphaned := true, incarnation := { row.incarnation with
        timers := _, tw_at_far := decide (delay = remaining) } } = _
    rw [exactAnchor]
    rfl

theorem finWait2Delay_bounds {timeout rto : U64} (bounded : rto.val ≤ 60000) :
    timeout.val ≤ (finWait2Delay timeout rto).val ∧
      7 * rto.val ≤ 2 * (finWait2Delay timeout rto).val := by
  unfold finWait2Delay
  have most : timeout.val ≤ U64.max := by scalar_tac
  rw [fullLimit_val, greater_val, UScalar.ofNatCore_val_eq, seq.FAR_val_max]
  unfold fullMs
  rw [U64.max_eq] at most ⊢
  omega

/-- Exact readback of the saturated deadline and the final-clock flag. -/
theorem armedFinWait2_deadline (row : conn.Conn B E) (released : row.orphaned = true) :
    let deadline := row.now.val + (finWait2Delay row.settings.fin_timeout_ms (rtoMs row)).val
    (armedFinWait2 row).incarnation.timers.time_wait.val = min deadline seq.FAR.val ∧
      (armedFinWait2 row).incarnation.tw_at_far = decide (deadline = seq.FAR.val) := by
  dsimp only
  simp only [armedFinWait2, released, ↓reduceIte, Library.u64_saturating_add_val]
  rw [seq.FAR_val_max]
  exact ⟨Nat.min_comm .., trivial⟩

/-- Setting the orphan wait updates only its configured delay. -/
theorem set_fin_timeout_eq (row : conn.Conn B E) (ms : U64) :
    alive.Conn.set_fin_timeout iR iM eR eM row ms =
      ok { row with settings.fin_timeout_ms := lesser ms conn.TCP_FIN_TIMEOUT_MAX_MS } := by
  unfold alive.Conn.set_fin_timeout
  rw [min64_eq, bind_ok]


end TcpEffect
