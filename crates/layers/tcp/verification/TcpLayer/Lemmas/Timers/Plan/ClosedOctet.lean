import TcpLayer.Effect.Output.PlanFirst
import TcpLayer.Lemmas.Timers.Plan.HeldTextFull

/-! # The octet owed into a closed window

After an expiry with the peer's window closed, one octet of the text sent before goes again (`plan_first_closed`,
RFC 9293 section 3.8.6.1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersPlan

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
  {row : conn.Conn B E}

/-- The first octet outstanding is owed into a closed window: SND.NXT is back at SND.UNA with text in the buffer. -/
structure ClosedOctet (row : conn.Conn B E) : Prop where
  next : row.incarnation.send.next = row.incarnation.send.una
  out : row.incarnation.send.una.val < row.incarnation.send.max.val
  closed : row.incarnation.send.window = 0#u64
  slow : row.incarnation.congestion.recovery ≠ .Fast
  text : row.send_buffer.len ≠ 0#usize
  mss : 0 < row.incarnation.agreed.send_mss.val

/-- Into a closed window goes one octet of the text sent before. -/
theorem plan_first_closed (owed : ClosedOctet row) : output.Conn.plan_first iR iM eR eM row = ok (some
    { seq := row.incarnation.send.una, text := 1#u64, flags := arrive.ACK ||| arrive.PSH }) := by
  obtain ⟨unsent, read, waits⟩ := unsent_total iR iM eR eM row
  obtain ⟨size, mss, -⟩ := data_mss_total iR iM eR eM row
  refine (TcpEffect.plan_first_effect iR iM eR eM row _).mpr (.probe read mss ?_)
  have positive : 0 < size.val := by
    cases (TcpEffect.data_mss_effect iR iM eR eM row _).mp mss with
    | hot _ => exact owed.mss
    | cold _ cold => exact (data_mss_cold_bounds cold).2 owed.mss
  have some_ : row.send_buffer.len.val ≠ (0#usize : Usize).val := fun same => owed.text (UScalar.eq_of_val_eq same)
  have zero : (0#usize : Usize).val = 0 := rfl
  have zero' : (0#u64 : U64).val = 0 := rfl
  have slow : TcpEffect.planFirstNotFast row.incarnation.congestion.recovery = true := by
    have := owed.slow
    cases rec_ : row.incarnation.congestion.recovery <;> simp_all [TcpEffect.planFirstNotFast]
  have out := owed.out
  have next := congrArg UScalar.val owed.next
  simp only [TcpEffect.planFirstZeroWinProbe, owed.closed, owed.next, slow, decide_true, Bool.true_and, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv]
  omega

end TcpLayerTopTimersPlan
