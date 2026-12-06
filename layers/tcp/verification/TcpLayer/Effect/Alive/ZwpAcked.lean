import FictionetLayerTcp

/-! # `Conn::zwp_acked`, the one place proofs read it

When an ACK answers a zero-window probe on `row`:
- Before the local SYN is acknowledged (`SND.UNA ≤ ISS`), `zwp_acked` clears
  `probe_since` to `FAR` and refreshes the cold mask (`zwpAckedBeforeSyn`).
- After the local SYN is acknowledged (`ISS < SND.UNA`), `zwp_acked` marks
  `probe_answered` if a probe was seen, restarts the stall and retry clocks at
  `now`, clears `probe_since`, `retransmissions` and `r1_advised`, and
  refreshes the cold mask (`zwpAckedAfterSyn`).

`zwp_acked_effect` states a run as `ZwpAckedRun`, one constructor per branch.
It is the only proof that unfolds `alive.Conn.zwp_acked`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row `refresh_cold_mask` gets when the local SYN is not yet acknowledged. -/
def zwpAckedBeforeSyn (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        retrans := { row.incarnation.retrans with probe_since := seq.FAR } } }

/-- The row `refresh_cold_mask` gets after the local SYN is acknowledged. -/
def zwpAckedAfterSyn (row : conn.Conn B E) : conn.Conn B E :=
  { row with
    incarnation :=
      { row.incarnation with
        probe_answered :=
          if row.incarnation.retrans.probe_seen then .Yes else row.incarnation.probe_answered
        outstanding_since := row.now
        retrans :=
          { row.incarnation.retrans with
            una_since := row.now
            retry_since := row.now
            probe_since := seq.FAR
            retransmissions := 0#u8
            r1_advised := false } } }

/-- What a run of `zwp_acked` on `row` answered. -/
inductive ZwpAckedRun (row : conn.Conn B E) : conn.Conn B E → Prop
  /-- Before SYN acknowledgment: only `probe_since` is cleared and the cold mask refreshed. -/
  | beforeSyn {row' : conn.Conn B E}
      (unacked : row.incarnation.send.una.val ≤ row.incarnation.send.iss.val)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (zwpAckedBeforeSyn row) = ok row') :
      ZwpAckedRun row row'
  /-- After SYN acknowledgment: the stall clock restarts and the cold mask is refreshed. -/
  | afterSyn {row' : conn.Conn B E}
      (acked : row.incarnation.send.iss.val < row.incarnation.send.una.val)
      (refresh : conn.Conn.refresh_cold_mask iR iM eR eM (zwpAckedAfterSyn row) = ok row') :
      ZwpAckedRun row row'

private theorem probe_answered_bind (row : conn.Conn B E) :
    (if row.incarnation.retrans.probe_seen then ok conn.Answered.Yes
      else ok row.incarnation.probe_answered) =
    ok (if row.incarnation.retrans.probe_seen then conn.Answered.Yes
      else row.incarnation.probe_answered) := by
  split <;> rfl

theorem zwp_acked_to_run {row row' : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM row = ok row') :
    ZwpAckedRun iR iM eR eM row row' := by
  unfold alive.Conn.zwp_acked at h
  by_cases hle : row.incarnation.send.una ≤ row.incarnation.send.iss
  · simp only [hle, ↓reduceIte] at h
    exact .beforeSyn hle h
  · simp only [hle, ↓reduceIte] at h
    rw [probe_answered_bind, bind_ok] at h
    exact .afterSyn (Nat.lt_of_not_ge hle) h

theorem zwp_acked_of_run {row row' : conn.Conn B E}
    (run : ZwpAckedRun iR iM eR eM row row') :
    alive.Conn.zwp_acked iR iM eR eM row = ok row' := by
  unfold alive.Conn.zwp_acked
  match run with
  | .beforeSyn (unacked := unacked) (refresh := refresh) =>
    simp only [show row.incarnation.send.una ≤ row.incarnation.send.iss from unacked, ↓reduceIte]
    exact refresh
  | .afterSyn (acked := acked) (refresh := refresh) =>
    simp only [show ¬ row.incarnation.send.una ≤ row.incarnation.send.iss from
      Nat.not_le_of_gt acked, ↓reduceIte]
    rw [probe_answered_bind, bind_ok]
    exact refresh

/-- The effect lemma of `Conn::zwp_acked`. -/
theorem zwp_acked_effect (row row' : conn.Conn B E) :
    alive.Conn.zwp_acked iR iM eR eM row = ok row' ↔ ZwpAckedRun iR iM eR eM row row' :=
  ⟨zwp_acked_to_run iR iM eR eM, zwp_acked_of_run iR iM eR eM⟩

end TcpEffect
