import RfcFormTcpCalls.AtEach
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Recoverable.ConnLogs

/-! # The timer runs while IP refuses a kept segment (`TimerRunsWhileKept`)

`TimerRunsWhileKept` holds of the reading the invariant carries (RFC 9293 §3.8.3). A step keeps the clause in two
moves. Its reading has the timer running wherever the reading before it had (`records`): it changes no record before
its place (`records_key`), adds a record (`fresh`), or goes on with the last incarnation of one, whose agreed values it
may settle (`last`). Then the log grows (`append`, `put_off`). -/

open TcpProtoSpec.HostForm
open TcpLayerTopRecoverable (key)
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left current_append_right)

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message : Type} {cs cs' : Nat → List (Inc Message)} {l es : List (CallsEv Message)} {nm : Nat}

/-- `timerRuns` reads the agreed values and the events of the incarnation the log has reached. -/
theorem timerRuns_congr {pre : List (HostEv Message)}
    (same : (current (cs' nm) (subLog nm pre).length).map key = (current (cs nm) (subLog nm pre).length).map key) :
    timerRuns cs' pre nm = timerRuns cs pre nm := by
  have read (c : Option (Inc Message × List (Ev Message))) :
      c.any (fun (c, evs) => retryRuns c.agreed (entries evs)) =
        (c.map key).any (fun k => retryRuns k.1 (entries k.2.2)) := by cases c <;> rfl
  unfold timerRuns
  rw [read, read, same]

/-- What the log says to the host before its place `i` is what it says at some place of the host's own log. -/
theorem toHostLog_take_eq (l : List (CallsEv Message)) (i : Nat) :
    ∃ j, toHostLog (l.take i) = (toHostLog l).take j :=
  ⟨(toHostLog (l.take i)).length, by
    have parts := congrArg toHostLog (List.take_append_drop i l)
    rw [toHostLog_append] at parts
    rw [← parts, List.take_left]⟩

/-- The reading after the step has every timer running that ran before it. -/
theorem TimerRunsWhileKept.records (kept : TimerRunsWhileKept cs l)
    (runs : ∀ j n, n ∈ names ((toHostLog l).take j) → timerRuns cs ((toHostLog l).take j) n = true →
      timerRuns cs' ((toHostLog l).take j) n = true) : TimerRunsWhileKept cs' l := by
  intro i nm pair tx more reason at_
  obtain ⟨named, timer⟩ := kept i nm pair tx more reason at_
  obtain ⟨j, same⟩ := toHostLog_take_eq l i
  rw [same] at named timer ⊢
  exact ⟨named, timer.imp_right (runs j nm named)⟩

theorem TimerRunsWhileKept.records_key (kept : TimerRunsWhileKept cs l)
    (frame : ∀ j n, (current (cs' n) (subLog n ((toHostLog l).take j)).length).map key =
      (current (cs n) (subLog n ((toHostLog l).take j)).length).map key) : TimerRunsWhileKept cs' l :=
  kept.records fun j n _ => (timerRuns_congr (frame j n)).trans

/-- A fresh record; the others stay. -/
theorem TimerRunsWhileKept.fresh (kept : TimerRunsWhileKept cs l) (new : nm ∉ names (toHostLog l))
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n) : TimerRunsWhileKept cs' l :=
  kept.records fun j n named timer => by
    have old := TcpLayerTopHandshakeHostLog.mem_names_take named
    unfold timerRuns at timer ⊢
    rwa [other n (fun same => new (same ▸ old)) old]

/-- The last incarnation of `nm` goes on. Its agreed values may settle, as they do in LISTEN and in SYN-SENT, when
the timer reads the events before them alike. -/
theorem TimerRunsWhileKept.last (kept : TimerRunsWhileKept cs l) {init : List (Inc Message)} {inc inc' : Inc Message}
    {more : List (Ev Message)} (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (length : (subLog nm (toHostLog l)).length = totalOwn init + inc.own.length)
    (carried : inc'.carried = inc.carried) (own : inc'.own = inc.own ++ more)
    (alike : ∀ evs, evs <+: inc.log → retryRuns inc'.agreed (entries evs) = retryRuns inc.agreed (entries evs))
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n) : TimerRunsWhileKept cs' l :=
  kept.records fun j n named timer => by
    unfold timerRuns at timer ⊢
    by_cases same : n = nm
    · subst same
      have inside : (subLog n ((toHostLog l).take j)).length ≤ totalOwn init + inc.own.length :=
        length ▸ TcpLayerTopHandshakeHostLog.subLog_length_take_le ..
      rw [before] at timer
      rw [after]
      by_cases early : (subLog n ((toHostLog l).take j)).length < totalOwn init
      · rw [current_append_left _ _ early] at timer ⊢
        exact timer
      · have late := Nat.le_of_not_lt early
        rw [current_append_right _ _ (List.cons_ne_nil _ _) late] at timer ⊢
        simp only [current, Option.any_some, carried, own] at timer ⊢
        rwa [List.take_append_of_le_length (by omega),
          alike _ ((List.prefix_append_right_inj _).mpr (List.take_prefix _ _))]
    · rwa [other n same (TcpLayerTopHandshakeHostLog.mem_names_take named)]

end TcpProtoSpec.HostCalls
