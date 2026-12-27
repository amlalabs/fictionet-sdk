import RfcFormTcpReading
import TcpLayer.Effect.Alive.OweKeepAlive

/-! # Where the keep-alive timer of a row starts

A row that may send a keep-alive counts its interval from a time at which the log shows
something moved: a segment sent or received, or a user call (`MovedAt`). The timer never starts
later than that, so the keep-alive is due no later than the interval after the last movement. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

/-- A segment sent or received, or a user call. -/
def Moves {M : Type} : Entry M → Prop
  | .sent .. | .received .. | .user .. => True
  | _ => False

/-- The log shows a movement at `t` or later. -/
def MovedAt {M : Type} (log : List (Entry M)) (t : Nat) : Prop :=
  ∃ e ∈ log, Moves e ∧ t ≤ e.time

theorem MovedAt.append {M : Type} {log : List (Entry M)} {t : Nat} (moved : MovedAt log t)
    (more : List (Entry M)) : MovedAt (log ++ more) t :=
  let ⟨e, member, moves, late⟩ := moved
  ⟨e, List.mem_append_left more member, moves, late⟩

/-- With nothing outstanding in a state that sends keep-alives (`KeepAliveEligible`): no
keep-alive outstanding on the log is none on the row (`last_keep_alive`), and with the idle timer
on the interval counts from no later than a movement of the log. -/
def KeepAliveRests {M : Type} (state : conn.State) (una max : U64) (idle : conn.Idle)
    (start last : U64) (a : Agreed) (log : List (Entry M)) : Prop :=
  TcpEffect.KeepAliveEligible state → max = una →
    (lastKeepAliveTime a (proj log) = none → last = seq.FAR) ∧
    (idle = .On → MovedAt log start.val)

/-- A log that grows without a keep-alive or an answer keeps the timer's start. -/
theorem KeepAliveRests.append {M : Type} {state : conn.State} {una max : U64} {idle : conn.Idle}
    {start last : U64} {a a' : Agreed} {log log' more : List (Entry M)}
    (rests : KeepAliveRests state una max idle start last a log) (grown : log' = log ++ more)
    (same : lastKeepAliveTime a' (proj log') = lastKeepAliveTime a (proj log)) :
    KeepAliveRests state una max idle start last a' log' := by
  intro eligible none
  obtain ⟨forgotten, moved⟩ := rests eligible none
  rw [same]
  exact ⟨forgotten, fun on => grown ▸ (moved on).append more⟩

/-- A row in a state that sends no keep-alives. -/
theorem KeepAliveRests.of_ineligible {M : Type} {state : conn.State} {una max : U64}
    {idle : conn.Idle} {start last : U64} {a : Agreed} {log : List (Entry M)}
    (ineligible : TcpEffect.eligibleFlag state = false) :
    KeepAliveRests state una max idle start last a log :=
  fun eligible _ => absurd ((TcpEffect.eligibleFlag_iff state).mpr eligible)
    (Bool.eq_false_iff.mp ineligible)

/-- After a movement at the timer's start with no keep-alive outstanding on the row. -/
theorem KeepAliveRests.of_moved {M : Type} {state : conn.State} {una max : U64} {idle : conn.Idle}
    {start last : U64} {a : Agreed} {log : List (Entry M)} (forgotten : last = seq.FAR)
    (moved : idle = .On → MovedAt log start.val) :
    KeepAliveRests state una max idle start last a log :=
  fun _ _ => ⟨fun _ => forgotten, moved⟩

end TcpLayerTopInv
