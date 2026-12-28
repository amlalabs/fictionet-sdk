import TcpLayer.Inv.TopInv.HoldLater
import TcpLayer.Inv.TopInv.RowDefs.WindowWaits

/-! # The wait for a probe on a row the offer holds

The probe is not due yet. A timer that stood still starts, and any other stays. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Bf Rn : Type} {M : Type} {row : conn.Conn Bf Rn} {a : Agreed} {log : List (Entry M)} {persist wake : U64}

/-- `arm_persist` leaves the timer at `armed`, and `hold` at `persist`: there, or sooner to try again in the next
millisecond, which it does only in one that octets are counted for. -/
theorem ProbesTimed.held {armed : U64} (timed : ProbesTimed row a log) (unowed : row.retrans.probe_owed = .No)
    (waits : row.now.val < row.timers.persist.val)
    (counted : row.send_cold.ts_bytes_at.val ≤ row.retrans.una_since.val)
    (first : row.retrans.probe_ms = 0#u64 →
      row.timers.persist.val ≤ row.retrans.una_since.val + (TcpEffect.rtoMs row).val ∨
        row.now.val ≤ row.retrans.una_since.val ∨ row.ecn.timer_hold = true)
    (arms : armed = row.timers.persist ∧ row.timers.persist ≠ seq.FAR ∨
      row.timers.persist = seq.FAR ∧ armed = core.num.U64.saturating_add row.now (TcpEffect.rtoMs row))
    (sooner : persist.val ≤ armed.val) (whole : row.send_cold.ts_bytes_at.val < row.now.val → persist = armed) :
    ProbesTimed { row with owes := false, incarnation.timers := { row.timers with persist := persist, wake := wake } }
      a log := by
  have least : persist.val ≤ row.timers.persist.val := sooner.trans
    (arms.elim (fun same => (congrArg UScalar.val same.1).le) fun new => new.1 ▸ le_far _)
  refine ⟨fun none_ => ?_, fun some_ => ?_, fun _ owed => (nomatch unowed.symm.trans owed), timed.put_off⟩
  · obtain ⟨restarted, -, -, -, timer⟩ := timed.first none_
    have runs : (row.ecn.timer_hold = true ∧ persist.val ≤ row.timers.retransmit.val) ∨
        persist.val ≤ row.now.val + (TcpEffect.rtoMs row).val :=
      arms.elim (fun same => (timer unowed).imp (fun held => ⟨held.1, least.trans held.2⟩)
        fun runs => least.trans (runs.resolve_left same.2)) fun new => .inr (sooner.trans (by
          rw [new.2, core.num.U64.saturating_add_val_eq]; exact Nat.min_le_right _ _))
    refine ⟨restarted, .inr ?_, .inr (.inl unowed), .inr (.inl unowed), fun _ => runs.imp_right .inr⟩
    rcases first none_ with soon | now_ | hold
    · exact .inr (.inl (least.trans soon))
    · exact runs.imp (·.1) (.inl <| ·.trans (Nat.add_le_add_right now_ _))
    · exact .inl hold
  · obtain ⟨last, earlier, went, kept⟩ := timed.next some_
    obtain rfl := whole (counted.trans_lt kept.later)
    have timer := (kept.timer unowed).imp_left fun held =>
      (⟨held.1, least.trans held.2⟩ : row.ecn.timer_hold = true ∧ persist.val ≤ row.timers.retransmit.val)
    refine ⟨last, earlier, went, .inr (timer.imp (·.1) fun runs => ?_), fun ends => (kept.over ends).imp_right fun runs =>
      ⟨unowed, arms.elim (·.1 ▸ runs.2) fun new => absurd runs.2.2 (by rw [new.1]; exact Nat.lt_irrefl _)⟩,
      kept.capped, kept.least, kept.spaced, fun _ => timer.imp_right least.trans, kept.later⟩
    exact .inl <| least.trans ((le_max_iff.mp runs).resolve_left (Nat.not_le_of_lt waits))

end TcpLayerTopInv
