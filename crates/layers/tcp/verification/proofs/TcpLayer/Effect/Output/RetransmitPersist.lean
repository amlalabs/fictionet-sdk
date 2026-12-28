import TcpLayer.Effect.Conn.TimersNone
import TcpLayer.Effect.Output.TickWaiter

/-! # The persist timer after a retransmission timeout

With anything outstanding the retransmission timer replaces the persist timer: whatever the
timeout does (retransmit, close at R2, return to LISTEN), it leaves the persist timer off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A row back in LISTEN has no timer set. -/
theorem passive_back_to_listen_persist_off {row out : conn.Conn B E}
    (run : arrive.Conn.passive_back_to_listen iR iM eR eM row = ok out) :
    out.incarnation.timers.persist = seq.FAR := by
  cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ out).mp run with
  | mk again =>
    rw [listen_again_eq] at again
    obtain rfl := Library.ok_inj again
    unfold TcpLayerPassiveBackToListen.abandon
    split <;> simp only [conn.Timers.NONE_eq]

theorem retransmit_timeout_persist_off {row out : conn.Conn B E} {now : U64}
    (outstanding : row.incarnation.send.max ≠ row.incarnation.send.una)
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) :
    out.incarnation.timers.persist = seq.FAR := by
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
  | listen _ _ _ _ _ listen => exact passive_back_to_listen_persist_off listen
  | close _ _ _ _ _ _ _ _ close =>
    rw [close_row_eq] at close
    obtain rfl := Library.ok_inj close
    simp only [conn.Timers.NONE_eq]
  | waitingFirst clear _ _ waiting _ =>
    refine absurd ?_ outstanding
    rw [conn.Conn.clear_limited_transmit_eq] at clear
    obtain rfl := Library.ok_inj clear
    exact waiting
  | retransmit _ _ _ _ _ _ _ _ _ _ _ rearm =>
    cases rearm with
    | keep _ => rfl
    | arm _ arm =>
      rw [arm_idle_eq] at arm
      obtain rfl := Library.ok_inj arm
      rfl

private theorem backoff_waiting_first_send {row out : conn.Conn B E} {now : U64} {syn : Bool}
    (run : output.Conn.backoff_waiting_first iR iM eR eM row now syn = ok out) :
    out.incarnation.state = row.incarnation.state ∧
      out.incarnation.send = row.incarnation.send := by
  have arm {x y : conn.Conn B E} (run : alive.Conn.arm_idle iR iM eR eM x = ok y) :
      y.incarnation.state = x.incarnation.state ∧ y.incarnation.send = x.incarnation.send := by
    rw [arm_idle_eq] at run
    obtain rfl := Library.ok_inj run
    exact ⟨rfl, rfl⟩
  cases (backoff_waiting_first_effect iR iM eR eM row now syn out).mp run with
  | idle_off => exact ⟨rfl, rfl⟩
  | idle_quiet _ _ _ first _ =>
    have armed := arm first
    exact armed
  | idle_keep_alive _ _ _ first _ owe second =>
    have again := arm second
    have armed := arm first
    cases (owe_keep_alive_effect iR iM eR eM _ now _).mp owe <;>
      exact ⟨again.1.trans armed.1, again.2.trans armed.2⟩

/-- A retransmission timeout leaves the persist timer off, or it only backed off for a first
segment that still waits, which keeps the state and the send variables. -/
theorem retransmit_timeout_persist {row out : conn.Conn B E} {now : U64}
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) :
    out.incarnation.timers.persist = seq.FAR ∨
      out.incarnation.state = row.incarnation.state ∧
        out.incarnation.send = row.incarnation.send := by
  by_cases outstanding : row.incarnation.send.max = row.incarnation.send.una
  · cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM row now out).mp run with
    | listen _ _ _ _ _ listen => exact Or.inl (passive_back_to_listen_persist_off listen)
    | close _ _ _ _ _ _ _ _ close =>
      rw [close_row_eq] at close
      obtain rfl := Library.ok_inj close
      exact Or.inl (by simp only [conn.Timers.NONE_eq])
    | waitingFirst clear _ _ _ backoff =>
      have kept := backoff_waiting_first_send backoff
      rw [conn.Conn.clear_limited_transmit_eq] at clear
      obtain rfl := Library.ok_inj clear
      exact Or.inr kept
    | retransmit clear _ _ waits =>
      refine absurd outstanding ?_
      rw [conn.Conn.clear_limited_transmit_eq] at clear
      obtain rfl := Library.ok_inj clear
      exact waits
  · exact Or.inl (retransmit_timeout_persist_off outstanding run)

/-- So no probe is due in a tick that retransmits. -/
theorem retransmit_timeout_persist_not_due {row out : conn.Conn B E} {now : U64}
    (outstanding : row.incarnation.send.max ≠ row.incarnation.send.una)
    (run : output.Conn.retransmit_timeout iR iM eR eM row now = ok out) :
    ¬ out.incarnation.timers.persist.val < seq.FAR.val := by
  rw [retransmit_timeout_persist_off outstanding run]
  exact Nat.lt_irrefl _

end TcpEffect
