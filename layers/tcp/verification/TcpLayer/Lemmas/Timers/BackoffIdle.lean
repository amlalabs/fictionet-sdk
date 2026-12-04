import FictionetLayerTcp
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc

/-! # The idle tail of `output.Conn.backoff_waiting_first`

`backoff_waiting_first` clears `keep_alive_owed`, rearms the idle timer against the backed-off RTO,
and, when the keep-alive deadline is still reached, owes the keep-alive again and rearms once
more (`output.rs`). The whole tail is one `arm_idle` of the backed-off row with the keep-alive
owed exactly when its deadline, computed with nothing owed, is reached.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersBackoffIdle

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A finite keep-alive deadline with nothing owed: the row is eligible and nothing is
outstanding. -/
theorem keepAliveDeadline_lt_far {Bf Rn : Type} {row : conn.Conn Bf Rn}
    (h : keepAliveDeadline row < seq.FAR.val) :
    (row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2) ∧
      row.send.max = row.send.una ∧ row.keep_alive_ms ≠ seq.FAR := by
  unfold keepAliveDeadline at h
  dsimp only at h
  split_ifs at h with hc
  · exact absurd h (Nat.lt_irrefl _)
  all_goals
    simp only [not_or, Bool.not_eq_false, ne_eq, Decidable.not_not] at hc
    obtain ⟨hms, helig, hmax, -⟩ := hc
    refine ⟨?_, hmax, hms⟩
    revert helig
    cases row.state <;> simp

/-- `keep_alive_due` on an eligible row with nothing outstanding owes the keep-alive. -/
theorem keep_alive_due_owed (row : conn.Conn B E) (now : U64)
    (hst : row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2)
    (hmax : row.send.max = row.send.una) :
    alive.Conn.keep_alive_due iR iM eR eM row now =
      ok { row with incarnation.keep_alive_owed := conn.KeepAlive.Owed } := by
  have hmax' : row.incarnation.send.max = row.incarnation.send.una := hmax
  unfold alive.Conn.keep_alive_due
  rcases hst with h | h | h <;> (change row.incarnation.state = _ at h) <;> simp [h, hmax']

/-- The idle tail of `backoff_waiting_first` on the backed-off row `backed` (nothing owed): one
`arm_idle` of `backed` with `keep_alive_owed := ko`, where `ko` is `Owed` exactly when the
keep-alive deadline of `backed` is reached at `now`. -/
theorem backoff_idle_tail (backed after : conn.Conn B E) (now : U64)
    (hno : backed.incarnation.keep_alive_owed = conn.KeepAlive.No)
    (run : (do
        let s1 ← alive.Conn.arm_idle iR iM eR eM backed
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.keep_alive_due iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1) = ok after) :
    ∃ ko : conn.KeepAlive,
      (ko = conn.KeepAlive.Owed ↔
        (keepAliveDeadline backed ≤ now.val ∧ keepAliveDeadline backed < seq.FAR.val)) ∧
      alive.Conn.arm_idle iR iM eR eM { backed with incarnation.keep_alive_owed := ko } =
        ok after := by
  have hka := TcpLayerTopCloseArriveSpec.keepAliveVal_val_eq_keepAliveDeadline backed
  obtain ⟨i1, w1, h1, -, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM backed
  rw [h1, bind_ok] at run
  unfold seq.reached at run
  rw [bind_ok] at run
  dsimp only at run
  have hself : ({ backed with incarnation.keep_alive_owed := conn.KeepAlive.No } : conn.Conn B E) =
      backed := by
    rw [← hno]
  by_cases hr : keepAliveDeadline backed ≤ now.val ∧ keepAliveDeadline backed < seq.FAR.val
  · have hb : ((TcpLayerTopCloseArriveSpec.keepAliveVal backed <= now) &&
        (TcpLayerTopCloseArriveSpec.keepAliveVal backed < seq.FAR)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by rw [UScalar.le_equiv, hka]; exact hr.1, by rw [UScalar.lt_equiv, hka]; exact hr.2⟩
    rw [hb, ite_eq_left (rfl : true = true)] at run
    obtain ⟨hst, hmax, -⟩ := keepAliveDeadline_lt_far hr.2
    rw [keep_alive_due_owed iR iM eR eM _ now (by exact hst) (by exact hmax), bind_ok] at run
    refine ⟨conn.KeepAlive.Owed, ⟨fun _ => hr, fun _ => rfl⟩, ?_⟩
    obtain ⟨i2, w2, h2, hi2, hw2⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM
      { backed with incarnation.keep_alive_owed := conn.KeepAlive.Owed }
    obtain ⟨i3, w3, h3, hi3, hw3⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM
      { backed with
          incarnation.timers := { backed.incarnation.timers with idle := i1, wake := w1 },
          incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal backed,
          incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal backed,
          incarnation.keep_alive_owed := conn.KeepAlive.Owed }
    rw [h3] at run
    rw [h2, ← run]
    have hi : i2 = i3 := UScalar.eq_of_val_eq (by rw [hi2, hi3]; rfl)
    have hw : w2 = w3 := UScalar.eq_of_val_eq (by rw [hw2, hw3, hi])
    subst hi; subst hw
    rfl
  · have hb : ((TcpLayerTopCloseArriveSpec.keepAliveVal backed <= now) &&
        (TcpLayerTopCloseArriveSpec.keepAliveVal backed < seq.FAR)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      rw [UScalar.le_equiv, UScalar.lt_equiv, hka]
      by_contra hc
      simp only [not_or, Decidable.not_not] at hc
      exact hr hc
    rw [hb] at run
    simp only [Bool.false_eq_true, ite_false] at run
    refine ⟨conn.KeepAlive.No, ⟨(fun h => by cases h), fun h => absurd h hr⟩, ?_⟩
    rw [hself, h1, run]

/-- The idle tail of `backoff_waiting_first` always returns. -/
theorem backoff_idle_tail_ok (backed : conn.Conn B E) (now : U64) :
    ∃ after, (do
        let s1 ← alive.Conn.arm_idle iR iM eR eM backed
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.keep_alive_due iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1) = ok after := by
  obtain ⟨i1, w1, h1, -, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM backed
  rw [h1, bind_ok]
  unfold seq.reached
  rw [bind_ok]
  split
  · rw [TcpLayerTopTimersTickRow.keep_alive_due_spec, bind_ok]
    exact ⟨_, (TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM _).choose_spec.choose_spec.1⟩
  · exact ⟨_, rfl⟩

/-- Outside the states that send keep-alives the idle tail is the single `arm_idle`. -/
theorem backoff_idle_tail_ineligible (backed : conn.Conn B E) (now : U64)
    (hno : backed.incarnation.keep_alive_owed = conn.KeepAlive.No)
    (hst : ¬ (backed.state = .Established ∨ backed.state = .CloseWait ∨
      backed.state = .FinWait2)) :
    (do
        let s1 ← alive.Conn.arm_idle iR iM eR eM backed
        let b1 ← seq.reached s1.incarnation.keep_alive_at now
        if b1 then do
          let s2 ← alive.Conn.keep_alive_due iR iM eR eM s1 now
          alive.Conn.arm_idle iR iM eR eM s2
        else ok s1) = alive.Conn.arm_idle iR iM eR eM backed := by
  obtain ⟨after, tail⟩ := backoff_idle_tail_ok iR iM eR eM backed now
  obtain ⟨ko, hko, arm⟩ := backoff_idle_tail iR iM eR eM backed after now hno tail
  cases ko with
  | Owed => exact absurd (keepAliveDeadline_lt_far (hko.mp rfl).2).1 hst
  | No =>
    have hself : ({ backed with incarnation.keep_alive_owed := conn.KeepAlive.No } :
        conn.Conn B E) = backed := by
      rw [← hno]
    rw [hself] at arm
    rw [tail, arm]

/-- A keep-alive owed only when its deadline with nothing owed is reached by `t`, a clock no later
than the row's: `KaOwedDue`. -/
theorem kaOwedDue_of_owed_due {Bf Rn : Type} {row : conn.Conn Bf Rn} {t : Nat}
    (ht : t ≤ row.now.val)
    (h : row.keep_alive_owed = conn.KeepAlive.No ∨
      (row.keep_alive_owed = conn.KeepAlive.Owed ∧
        keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.No } :
          conn.Conn Bf Rn) ≤ t ∧
        keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.No } :
          conn.Conn Bf Rn) < seq.FAR.val)) :
    KaOwedDue row := by
  rcases h with h | ⟨-, hle, hlt⟩
  · exact KaOwedDue.of_no h
  · intro _ _
    have k := KaOwedDue.at_deadline hle hlt
    change row.keep_alive_from.val + row.keep_alive_ms.val ≤ t ∧
      row.keep_alive_from.val + row.keep_alive_ms.val < seq.FAR.val ∧
      (row.last_keep_alive ≠ seq.FAR → row.last_keep_alive.val + row.rtt.rto.val ≤ t) at k
    obtain ⟨k1, k2, k3⟩ := k
    exact ⟨by omega, k2, fun hl => by have := k3 hl; omega⟩

/-- A keep-alive owed only when its deadline with nothing owed is finite: keep-alives are on. -/
theorem owed_due_keep_alive_on {Bf Rn : Type} {row : conn.Conn Bf Rn} {t : Nat}
    (h : row.keep_alive_owed = conn.KeepAlive.No ∨
      (row.keep_alive_owed = conn.KeepAlive.Owed ∧
        keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.No } :
          conn.Conn Bf Rn) ≤ t ∧
        keepAliveDeadline ({ row with incarnation.keep_alive_owed := conn.KeepAlive.No } :
          conn.Conn Bf Rn) < seq.FAR.val))
    (hfar : row.keep_alive_ms = seq.FAR) : row.keep_alive_owed = conn.KeepAlive.No := by
  rcases h with h | ⟨-, -, hlt⟩
  · exact h
  · exact absurd hfar (keepAliveDeadline_lt_far hlt).2.2

end TcpLayerTopTimersBackoffIdle

#print axioms TcpLayerTopTimersBackoffIdle.backoff_idle_tail
#print axioms TcpLayerTopTimersBackoffIdle.backoff_idle_tail_ok
