import TcpLayer.Top.Join.Learned
import TcpLayer.Top.Wake.ErroredRows
import TcpLayer.Top.Wake.Rests

/-! # An ICMP error leaves the host at rest

Unless it reports a path MTU, an ICMP error gives no connection anything to send and sets no timer, and what the layer below put off
stays put off. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock
open TcpLayerTopTimersQuiet (FullRing)
open DatagramsEffect (TellsNoMtu)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s next : Tcp M Bf Rn Rw Ow} {t : Nat}

/-- A row with a reset to send says so. -/
def ResetsTracked (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ i row, SlotSome mem s i row → row.reset ≠ .None → row.owes = true

theorem resets_tracked {laws : TcpStorageLaws mem} {config key cookieKey deviceMtu log h}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) : ResetsTracked mem s :=
  have ⟨_, _, base⟩ := rel
  have ⟨_, _, _, _, due⟩ := base.1.toRel.witness
  due.pending_reset_tracked

/-- An ICMP error that reports no path MTU, and comes no later than `t`, keeps the host at rest. -/
theorem RestsAt.hears_error (laws : TcpStorageLaws mem) (rests : RestsAt mem s t) (tracked : ResetsTracked mem s)
    {now protocol answer}
    {e : fictionet_interface_datagrams.Errored (Slice U8)} (quiet : TellsNoMtu e) (by_ : callTime now ≤ t)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error protocol e)) = ok (answer, next)) :
    RestsAt mem next t ∧ ResetsTracked mem next := by
  have ⟨rows, rest⟩ := Errored.of_arrive laws quiet run
  rw [stepped_eq] at rows rest
  have mask : next.deferred_mask = s.deferred_mask := by rw [rest]
  have full : FullRing mem s → FullRing mem next := by rw [rest]; exact id
  have clock (some_ : s.deferred_mask ≠ 0#u8) : next.clock = s.clock := UScalar.eq_of_val_eq (by
    have := (rests.putOff some_).1
    rw [rest]; exact (effNow_val s now).trans (by omega))
  refine ⟨{
    far := rests.far
    owed := by rw [rest]; exact rests.owed
    putOff := fun some_ => ?_
    timeouts := fun some_ i row slot => ?_
    rows := fun i row slot => ?_ }, fun i row slot some_ => ?_⟩
  · rw [mask] at some_
    rw [clock some_, show next.deferred_at = s.deferred_at by rw [rest]]
    exact rests.putOff some_
  · obtain ⟨old, prior, errored⟩ := rows.back i row slot
    rcases errored.timers with ⟨-, same, -⟩ | ⟨-, none_⟩
    · rw [same]; exact rests.timeouts (mask ▸ some_) i old prior
    · rw [none_]; exact rests.far
  · obtain ⟨old, prior, errored⟩ := rows.back i row slot
    obtain ⟨owes, later⟩ := rests.rows i old prior
    refine ⟨?_, fun free => ?_⟩
    · have old_ : old.owes = true → row.incarnation.state = .Closed ∧ (next.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 ∧ FullRing mem
          next :=
        fun yes => by
          obtain ⟨closed, marked, ring⟩ := owes.resolve_left (by simp [yes])
          exact ⟨by_contra fun open_ => errored.open_ open_ closed, mask ▸ marked, full ring⟩
      by_cases yes : old.owes = true
      · exact .inr (old_ yes)
      · refine .inl ?_
        rcases errored.owes with same | ⟨-, same⟩
        · rw [same]; simpa using yes
        · cases reset : old.reset with
          | None => rw [same, reset]; rfl
          | Owed => exact absurd (tracked i old prior (by simp [reset])) yes
    · rcases errored.timers with ⟨same, -, marks⟩ | ⟨none_, -⟩
      · rw [same]; exact later (by simpa only [TcpLayerTopTimersWakeStep.isDefRow, mask, marks] using free)
      · rw [none_, conn.Timers.NONE_eq]; exact rests.far
  · obtain ⟨old, prior, errored⟩ := rows.back i row slot
    rw [errored.reset] at some_
    rcases errored.owes with same | ⟨-, same⟩
    · rw [same]; exact tracked i old prior some_
    · rw [same]; cases reset : old.reset with
      | None => exact absurd reset some_
      | Owed => rfl

/-- The lesson that TCP is asked for changes neither. -/
theorem RestsAt.learned (rests : RestsAt mem s t) (tracked : ResetsTracked mem s) {lesson}
    (run : (tcpLearns mem).learned s = ok (lesson, next)) : RestsAt mem next t ∧ ResetsTracked mem next := by
  cases Library.ok_inj ((learned_eq mem s).symm.trans run)
  exact ⟨rests.frame { rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩ } fun _ => rfl, tracked⟩

#print axioms RestsAt.hears_error

end TcpTop
