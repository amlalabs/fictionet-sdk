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
import TcpLayer.Effect.Alive.KeepAliveDue
import TcpLayer.Effect.Seq.Reached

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
    ∃ (ko : conn.KeepAlive) (ackOwed : Bool) (ackAt : U64),
      (ko = conn.KeepAlive.Owed ↔
        (keepAliveDeadline backed ≤ now.val ∧ keepAliveDeadline backed < seq.FAR.val)) ∧
      TcpEffect.DelayedAck backed
        { backed with
          incarnation.ack_owed := ackOwed,
          incarnation.timers := { backed.incarnation.timers with ack := ackAt } } ∧
      alive.Conn.arm_idle iR iM eR eM
        { backed with
          incarnation.keep_alive_owed := ko,
          incarnation.ack_owed := ackOwed,
          incarnation.timers := { backed.incarnation.timers with ack := ackAt } } =
        ok after := by
  have hka := TcpLayerTopCloseArriveSpec.keepAliveVal_val_eq_keepAliveDeadline backed
  obtain ⟨i1, w1, h1, -, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM backed
  rw [h1, bind_ok] at run
  rw [TcpLayerTier1.reached_eq_le_lt] at run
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
    by_cases hack : backed.incarnation.timers.ack = seq.FAR
    · rw [TcpEffect.keep_alive_due_owed_eq iR iM eR eM _ now (by exact hst) (by exact hmax) (by exact hack),
        bind_ok] at run
      refine ⟨conn.KeepAlive.Owed, backed.incarnation.ack_owed, backed.incarnation.timers.ack,
        ⟨fun _ => hr, fun _ => rfl⟩, .kept rfl rfl, ?_⟩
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
    · have hsettle := TcpEffect.settle_eq
        { ({ backed.incarnation.timers with idle := i1, wake := w1 } : conn.Timers) with ack := seq.FAR }
      rw [TcpEffect.keep_alive_due_owed_ack_eq iR iM eR eM _ now (by exact hst) (by exact hmax)
        (by exact hack) hsettle, bind_ok] at run
      refine ⟨conn.KeepAlive.Owed, true, seq.FAR,
        ⟨fun _ => hr, fun _ => rfl⟩, .owedNow hst hmax hack rfl rfl, ?_⟩
      obtain ⟨i2, w2, h2, hi2, hw2⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM
        { backed with
            incarnation.keep_alive_owed := conn.KeepAlive.Owed,
            incarnation.ack_owed := true,
            incarnation.timers := { backed.incarnation.timers with ack := seq.FAR } }
      obtain ⟨i3, w3, h3, hi3, hw3⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM
        (TcpEffect.owedAckRow
          { backed with
              incarnation.timers := { backed.incarnation.timers with idle := i1, wake := w1 },
              incarnation.keep_alive_at := TcpLayerTopCloseArriveSpec.keepAliveVal backed,
              incarnation.user_timeout_at := TcpLayerTopCloseArriveSpec.userTimeoutVal backed }
          (TcpEffect.wakeOf
            { ({ backed.incarnation.timers with idle := i1, wake := w1 } : conn.Timers) with
              ack := seq.FAR }))
      rw [h3] at run
      rw [h2, ← run]
      have hi : i2 = i3 := UScalar.eq_of_val_eq (by rw [hi2, hi3]; rfl)
      have hw : w2 = w3 := UScalar.eq_of_val_eq (by rw [hw2, hw3, hi]; rfl)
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
    refine ⟨conn.KeepAlive.No, backed.incarnation.ack_owed, backed.incarnation.timers.ack,
      ⟨(fun h => by cases h), fun h => absurd h hr⟩, .kept rfl rfl, ?_⟩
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
  rw [TcpLayerTier1.reached_eq_le_lt]
  rw [bind_ok]
  split
  · have total : ∀ s1 : conn.Conn B E, ∃ kept, alive.Conn.keep_alive_due iR iM eR eM s1 now = ok kept := by
      intro s1
      by_cases owed : TcpEffect.KeepAliveEligible s1.incarnation.state ∧
          s1.incarnation.send.max = s1.incarnation.send.una
      · by_cases hack : s1.incarnation.timers.ack = seq.FAR
        · exact ⟨_, TcpEffect.keep_alive_due_owed_eq iR iM eR eM s1 now owed.1 owed.2 hack⟩
        · exact ⟨_, TcpEffect.keep_alive_due_owed_ack_eq iR iM eR eM s1 now owed.1 owed.2 hack
            (TcpEffect.settle_eq { s1.incarnation.timers with ack := seq.FAR })⟩
      · exact ⟨_, TcpEffect.keep_alive_due_restart_eq iR iM eR eM s1 now owed⟩
    rw [(total _).choose_spec, bind_ok]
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
  obtain ⟨ko, ackOwed, ackAt, hko, hda, arm⟩ := backoff_idle_tail iR iM eR eM backed after now hno tail
  obtain ⟨ha, ht⟩ := hda.kept_of (fun h => hst h.1)
  cases ko with
  | Owed => exact absurd (keepAliveDeadline_lt_far (hko.mp rfl).2).1 hst
  | No =>
    have hself : ({ backed with
        incarnation.keep_alive_owed := conn.KeepAlive.No,
        incarnation.ack_owed := ackOwed,
        incarnation.timers := { backed.incarnation.timers with ack := ackAt } } :
        conn.Conn B E) = backed := by
      have ha' : ackOwed = backed.incarnation.ack_owed := ha
      have ht' : ackAt = backed.incarnation.timers.ack := ht
      rw [ha', ht', ← hno]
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
