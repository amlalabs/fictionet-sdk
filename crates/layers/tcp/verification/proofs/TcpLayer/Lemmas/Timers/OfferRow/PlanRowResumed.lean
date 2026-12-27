import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.User.SynUnsent
import TcpLayer.Lemmas.Timers.OfferRow.ResumeSettled

/-! # A row and the row `resume_wait` leaves are planned alike (`plan_row_resumed`) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopTimersOfferRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

theorem plan_row_resumed {row waited : conn.Conn B E} {key : Array U8 32#usize} {micros : Std.U64}
    {built : output.Built} {now : U64}
    (atTime : row.now = now) (wait : output.Conn.resume_wait iR iM eR eM row = ok waited)
    (seats : TcpEffect.synUnsent row = true → waited = row) :
    plan_row iR iM eR eM row key micros built now = plan_row iR iM eR eM waited key micros built now := by
  cases unsent : TcpEffect.synUnsent row with
  | true => rw [seats unsent]
  | false =>
    have settled := resume_wait_settled wait
    obtain ⟨_, _, rfl⟩ := TcpEffect.resume_wait_shape wait
    have still (timers : conn.Timers) : TcpEffect.synUnsent { row with incarnation.timers := timers } = false := unsent
    simp only [TcpEffect.plan_row_eq, TcpEffect.plan_row_clock atTime, bind_ok, TcpEffect.syn_unsent_eq, unsent, still, Bool.false_eq_true, ↓reduceIte, wait, settled]

end TcpLayerTopTimersOfferRow
