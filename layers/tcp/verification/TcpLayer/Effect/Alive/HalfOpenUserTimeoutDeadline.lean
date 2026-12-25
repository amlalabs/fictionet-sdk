import FictionetLayerTcp.Groups.alive_Conn_half_open_user_timeout_deadline
import FictionetLayerTcp.Groups.conn_COLD_DEFERRED
import TcpLayer.Effect.Alive.ResendUntil
import TcpLayer.Effect.Seq.Max64

/-! # `Conn::half_open_user_timeout_deadline`, the one place proofs read it

The user timeout of a listener's half-open connection: never (`FAR`) before
its SYN,ACK timed out once; after, the timeout after `outstanding_since` once
the resend has gone or was put off by the layer below (`resendLeft`), and
until then no sooner than the resend may still go (`resendUntil`; `halfOpenUserTimeoutAt`).
Nothing changes. `half_open_user_timeout_deadline_eq` is the only proof that
unfolds `alive.Conn.half_open_user_timeout_deadline`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Whether the segment a retransmission timeout asks for has gone, or was put
off by the layer below. -/
def resendLeft (row : conn.Conn B E) : Bool :=
  (row.incarnation.send.next > row.incarnation.send.una) ||
    ((row.incarnation.cold_mask &&& conn.COLD_DEFERRED) != 0#u8)

/-- Right after a timeout, with SND.NXT back at SND.UNA and nothing put off,
the segment has not left. -/
theorem resendLeft_false {row : conn.Conn B E}
    (back : row.incarnation.send.next.val ≤ row.incarnation.send.una.val)
    (clear : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) : resendLeft row = false := by
  have none : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8 :=
    UScalar.eq_of_val_eq (by rw [UScalar.val_and, clear]; rfl)
  have at_ : ¬ row.incarnation.send.next > row.incarnation.send.una := Nat.not_lt.mpr back
  simp only [resendLeft, at_, none, decide_false, bne_self_eq_false, Bool.or_self]

/-- The segment has not left exactly when SND.NXT is back at SND.UNA and
nothing was put off. -/
theorem resendLeft_eq_false_iff {row : conn.Conn B E} : resendLeft row = false ↔
    row.incarnation.send.next.val ≤ row.incarnation.send.una.val ∧
      (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  refine ⟨fun h => ?_, fun h => resendLeft_false h.1 h.2⟩
  obtain ⟨at_, none⟩ := Bool.or_eq_false_iff.mp h
  refine ⟨Nat.not_lt.mp (of_decide_eq_false at_), ?_⟩
  have zero : (row.incarnation.cold_mask &&& conn.COLD_DEFERRED) = 0#u8 := bne_eq_false_iff_eq.mp none
  rw [← UScalar.val_and, zero]
  rfl

/-- `resendLeft` reads SND.UNA, SND.NXT and the put-off mark, nothing else. -/
theorem resendLeft_congr {a b : conn.Conn B E} (una : a.incarnation.send.una = b.incarnation.send.una)
    (next : a.incarnation.send.next = b.incarnation.send.next)
    (mark : a.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val =
      b.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) : resendLeft a = resendLeft b := by
  have same : a.incarnation.cold_mask &&& conn.COLD_DEFERRED = b.incarnation.cold_mask &&& conn.COLD_DEFERRED :=
    UScalar.eq_of_val_eq (by rw [UScalar.val_and, UScalar.val_and, mark])
  simp only [resendLeft, una, next, same]

/-- When a listener's half-open connection's user timeout expires. -/
def halfOpenUserTimeoutAt (row : conn.Conn B E) : U64 :=
  if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR
  else if resendLeft row then
    core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms
  else greater (core.num.U64.saturating_add row.incarnation.outstanding_since row.settings.user_timeout_ms)
    (resendUntil row)

/-- The effect lemma of `Conn::half_open_user_timeout_deadline`. -/
theorem half_open_user_timeout_deadline_eq (row : conn.Conn B E) :
    alive.Conn.half_open_user_timeout_deadline iR iM eR eM row = ok (halfOpenUserTimeoutAt row) := by
  unfold alive.Conn.half_open_user_timeout_deadline halfOpenUserTimeoutAt resendLeft
  simp only [lift, bind_ok, max64_eq, resend_until_eq]
  split_ifs <;> rfl

end TcpEffect
