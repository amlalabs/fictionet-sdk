import FictionetLayerTcp.Groups.output_Conn_plan_ask
import Library
import TcpLayer.Effect.Output.ProbeAt
import TcpLayer.Effect.Output.Probing
import TcpLayer.Effect.Seq.Reached

/-! # `Conn::plan_ask`, the one place proofs read it

`plan_ask` plans an empty ACK at SND.NXT - 1 that asks the peer for an answer, or nothing. While the
row probes a closed window that is the window's probe (RFC 9293 section 3.8.6.1), due when it is owed
or its time has come (`probeAt`). Else it is a keep-alive (section 3.8.4), when one is owed with
nothing outstanding. An acknowledgment owed goes first, but only one before a probe (`askDue`).

`plan_ask_eq` states the run, and is the only proof that unfolds `output.Conn.plan_ask`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- An empty segment that asks for an answer goes now. -/
def askDue (self : conn.Conn B E) : Bool :=
  if probing self then
    match self.incarnation.retrans.probe_owed with
    | .Next => true
    | .Owed => !self.incarnation.ack_owed
    | .No => decide ((probeAt self).val ≤ self.now.val ∧ (probeAt self).val < seq.FAR.val) &&
        !self.incarnation.ack_owed
  else
    (match self.incarnation.keep_alive_owed with | .No => false | .Owed => true) &&
      decide (self.incarnation.send.max = self.incarnation.send.una) && !self.incarnation.ack_owed

/-- An acknowledgment owed goes first, unless one went before the probe already. -/
theorem ack_not_owed_of_askDue {self : conn.Conn B E} (due : askDue self = true)
    (first : self.incarnation.retrans.probe_owed ≠ .Next) : self.incarnation.ack_owed = false := by
  unfold askDue at due
  cases owed : self.incarnation.retrans.probe_owed with
  | Next => exact absurd owed first
  | _ => split at due <;> simp_all

/-- On a closed window the segment is a probe that is owed, or whose time has come. -/
theorem probe_due_of_askDue {self : conn.Conn B E} (due : askDue self = true) (on : probing self = true) :
    self.incarnation.retrans.probe_owed ≠ .No ∨
      (probeAt self).val ≤ self.now.val ∧ (probeAt self).val < seq.FAR.val := by
  unfold askDue at due
  rw [ite_eq_left on] at due
  cases owed : self.incarnation.retrans.probe_owed with
  | No =>
    simp only [owed, Bool.and_eq_true, decide_eq_true_eq] at due
    exact .inr due.1
  | Owed | Next => exact .inl nofun

/-- Off a closed window the segment is a keep-alive, and one is owed. -/
theorem keep_alive_owed_of_askDue {self : conn.Conn B E} (due : askDue self = true) (quiet : probing self = false) :
    self.incarnation.keep_alive_owed = .Owed := by
  unfold askDue at due
  rw [quiet] at due
  cases owed : self.incarnation.keep_alive_owed with
  | No => simp [owed] at due
  | Owed => rfl

/-- What is due stays due as the row's clock goes on. -/
theorem askDue_later {self : conn.Conn B E} {now : U64} (later : self.now.val ≤ now.val) (due : askDue self = true) :
    askDue { self with now := now } = true := by
  unfold askDue at due ⊢
  rw [show probing { self with now := now } = probing self from probing_frame rfl rfl,
    show probeAt { self with now := now } = probeAt self from rfl]
  split at due
  · cases owed : self.incarnation.retrans.probe_owed <;>
      simp only [↓reduceIte, *, Bool.and_eq_true, decide_eq_true_eq] at due ⊢
    · exact ⟨⟨due.1.1.trans later, due.1.2⟩, due.2⟩
    · exact due
  · simp only [↓reduceIte, *, Bool.false_eq_true]

/-- The effect lemma of `plan_ask`, the only proof that unfolds it. -/
theorem plan_ask_eq (self : conn.Conn B E) :
    output.Conn.plan_ask iR iM eR eM self =
      if askDue self then do
        let below ← self.incarnation.send.next - 1#u64
        ok (some ({ seq := below, text := 0#u64, flags := arrive.ACK } : output.Plan))
      else ok none := by
  unfold output.Conn.plan_ask askDue
  rw [probing_eq, bind_ok]
  cases probing self
  · cases self.incarnation.keep_alive_owed <;> cases self.incarnation.ack_owed <;>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] <;> rfl
  · cases self.incarnation.retrans.probe_owed <;> cases self.incarnation.ack_owed <;>
      simp only [probe_at_eq, TcpLayerTier1.seq_reached_eq, ↓reduceIte, bind_ok, uncurry_apply_pair] <;> rfl

/-- What a segment of `plan_ask` is due for: the probe of a closed window, or a keep-alive. -/
theorem plan_ask_due {self : conn.Conn B E} {plan : output.Plan}
    (run : output.Conn.plan_ask iR iM eR eM self = ok (some plan)) : askDue self = true := by
  rw [plan_ask_eq] at run
  split at run
  · assumption
  · cases Library.ok_inj run

/-- A segment of `plan_ask`: an empty ACK at SND.NXT - 1, with nothing outstanding. -/
theorem plan_ask_some {self : conn.Conn B E} {plan : output.Plan}
    (run : output.Conn.plan_ask iR iM eR eM self = ok (some plan)) :
    self.incarnation.send.max = self.incarnation.send.una ∧
      plan.seq.val + 1 = self.incarnation.send.next.val ∧ plan.text = 0#u64 ∧ plan.flags = arrive.ACK := by
  have due := plan_ask_due iR iM eR eM run
  rw [plan_ask_eq, ite_eq_left due] at run
  obtain ⟨below, minus, run⟩ := Library.bind_ok_inv run
  obtain rfl := Option.some.inj (Library.ok_inj run).symm
  obtain ⟨le, below_val⟩ := Library.sub_ok_val minus
  refine ⟨?_, (congrArg (· + 1) below_val).trans (Nat.sub_add_cancel le), rfl, rfl⟩
  unfold askDue at due
  split at due
  · exact (probing_iff.mp ‹_›).2.1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at due
    exact due.1.2

/-- `plan_ask` answers whenever SND.NXT is past 0, for the one subtraction it makes. -/
theorem plan_ask_total (self : conn.Conn B E) (past : 1 ≤ self.incarnation.send.next.val) :
    ∃ out, output.Conn.plan_ask iR iM eR eM self = ok out := by
  obtain ⟨below, minus, -⟩ := Library.sub_ok self.incarnation.send.next 1#u64 past
  rw [plan_ask_eq, minus, bind_ok]
  split <;> exact ⟨_, rfl⟩

end TcpEffect
