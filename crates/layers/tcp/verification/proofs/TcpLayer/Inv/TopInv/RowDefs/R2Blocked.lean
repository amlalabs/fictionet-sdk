import FictionetLayerTcp.Groups.conn_R1_RETRANSMISSIONS
import FictionetLayerTcp.Groups.seq_FAR
import TcpLayer.Effect.Alive.ResendAnswered

/-! # A row that R2 keeps from sending again

`R2Blocked` says that R2 (RFC 9293 3.8.3) denies what would go again, and `ProbeStopped` that it denies the window probe
that is due: the row owes nothing then, and ends as its timer runs out. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
set_option autoImplicit false

namespace TcpLayerTopStreamResendGate

/-- `check_retrans_r1_r2` denies a resend (`TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec`):
more than R1 timeouts, no answered resend into the closed window, and the R2 time since the stall's clock
has passed (the probe clock at `FAR` is no clock). -/
def R2Blocked {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  let syn : Bool := decide (row.incarnation.send.una = row.incarnation.send.iss)
  let zwp : Bool := !syn && (row.incarnation.send.window == 0#u64)
  let zwpAnswered : Prop :=
    row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧
      TcpEffect.resendAnswered row = true
  let since : U64 := if zwp then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
  let r2 : U64 := if syn then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
  ¬ zwpAnswered ∧ ¬ (zwp = true ∧ since = seq.FAR) ∧
    r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
    conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val

/-- The limit, once reached, stays reached as the clock advances. -/
theorem R2Blocked.mono {B E : Type} {row : conn.Conn B E} {now later : U64}
    (blocked : R2Blocked row now) (le : now.val ≤ later.val) : R2Blocked row later := by
  obtain ⟨unanswered, started, finite, elapsed, count⟩ := blocked
  exact ⟨unanswered, started, finite, elapsed.trans (Nat.sub_le_sub_right le _), count⟩

/-- More timeouts leave the limit reached. -/
theorem R2Blocked.counted {B E : Type} {row : conn.Conn B E} {now : U64} {count : U8} (blocked : R2Blocked row now)
    (more : row.incarnation.retrans.retransmissions.val ≤ count.val) :
    R2Blocked { row with incarnation.retrans.retransmissions := count } now :=
  ⟨blocked.1, blocked.2.1, blocked.2.2.1, blocked.2.2.2.1, blocked.2.2.2.2.trans_le more⟩

/-- `R2Blocked` reads SND.UNA, SND.MAX, ISS, the window, the probe answer, the clocks of the stall, the count of timeouts
and the two limits. -/
theorem R2Blocked.frame_fields {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (blocked : R2Blocked row now)
    (una : row'.incarnation.send.una = row.incarnation.send.una)
    (iss : row'.incarnation.send.iss = row.incarnation.send.iss)
    (window : row'.incarnation.send.window = row.incarnation.send.window)
    (answered : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (max : row'.incarnation.send.max = row.incarnation.send.max)
    (probe : row'.incarnation.retrans.probe_since = row.incarnation.retrans.probe_since)
    (since : row'.incarnation.retrans.retry_since = row.incarnation.retrans.retry_since)
    (r2Syn : row'.incarnation.retrans.r2_syn_ms = row.incarnation.retrans.r2_syn_ms)
    (count : row'.incarnation.retrans.retransmissions = row.incarnation.retrans.retransmissions)
    (r2 : row'.settings.r2_ms = row.settings.r2_ms) : R2Blocked row' now := by
  simp only [R2Blocked, TcpEffect.resendAnswered_iff] at blocked ⊢
  rw [una, iss, window, answered, max, probe, since, r2Syn, count, r2]
  exact blocked

/-- A step that keeps the whole retransmission state. -/
theorem R2Blocked.frame {B E : Type} {row row' : conn.Conn B E} {now : U64}
    (blocked : R2Blocked row now)
    (send : row'.incarnation.send = row.incarnation.send)
    (answered : row'.incarnation.probe_answered = row.incarnation.probe_answered)
    (retrans : row'.incarnation.retrans = row.incarnation.retrans)
    (r2 : row'.settings.r2_ms = row.settings.r2_ms) : R2Blocked row' now :=
  blocked.frame_fields (congrArg (·.una) send) (congrArg (·.iss) send) (congrArg (·.window) send) answered
    (congrArg (·.max) send) (congrArg (·.probe_since) retrans) (congrArg (·.retry_since) retrans)
    (congrArg (·.r2_syn_ms) retrans) (congrArg (·.retransmissions) retrans) r2

end TcpLayerTopStreamResendGate

namespace TcpLayerTopInv

/-- R2 stops at `clock` the window probe that the row owes, or that the layer below put off. -/
def ProbeStopped {B E : Type} (row : conn.Conn B E) (clock : U64) : Prop :=
  (row.incarnation.retrans.probe_owed ≠ .No ∨ row.incarnation.retrans.first_handoff = .Deferred) ∧
    TcpLayerTopStreamResendGate.R2Blocked row clock

end TcpLayerTopInv
