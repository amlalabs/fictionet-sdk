import Library
import FictionetStack.Groups.sockets_tcp_TcpSockets
import FictionetStack.Groups.sockets_udp_UdpSockets

/-! # What every answer of a run meets, and the walk of a translated body for a table's clock and marks

`Answers x Q`: every answer the run `x` gives meets `Q`. It is read through a bind, through a pair, and at a
returned value, so a fact about a translated function is stated on the call and used where the call stands.

`MarksKept o s`: the table `s` has the clock of `o`, and each of the marks `touched` and `pending` that was set in `o`
is set in `s`. `clock_run o` walks a translated body of the stack for one fact: every TCP table an answer holds is
`MarksKept` from `o`. It reads a call it meets from the fact that call registered with `clock_known`, and asks nothing of a call
that gives back no table. It unfolds nothing: the body it walks is the one the proof unfolded. -/

universe u

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect.ClockKept

/-- Every answer of the run `x` meets `Q`. A run that does not return has none. -/
def Answers {α : Type u} (x : Result α) (Q : α → Prop) : Prop := ∀ a, x = ok a → Q a

/-- The answer of a run that returned. -/
theorem Answers.of_run {α : Type u} {x : Result α} {Q : α → Prop} {a : α} (all : Answers x Q) (ran : x = ok a) :
    Q a := all a ran

/-- A run that returns `a` at once. -/
theorem Answers.ok_of {α : Type u} {a : α} {Q : α → Prop} (holds : Q a) : Answers (ok a) Q := by
  intro b same
  cases Library.ok_inj same
  exact holds

/-- Nothing is asked of the answers. -/
theorem Answers.any {α : Type u} (x : Result α) : Answers x (fun _ => True) := fun _ _ => trivial

/-- One run, then the next on its answer. -/
theorem Answers.bind {α β : Type u} {x : Result α} {g : α → Result β} {P : α → Prop} {Q : β → Prop}
    (first : Answers x P) (rest : ∀ a, P a → Answers (g a) Q) : Answers (Std.bind x g) Q := by
  intro b run
  obtain ⟨a, ran, run⟩ := Library.bind_ok_inv run
  exact rest a (first a ran) b run

/-- A run on the two halves of a pair. -/
theorem Answers.pair {α β γ : Type u} {f : α → β → Result γ} {p : α × β} {Q : γ → Prop}
    (rest : ∀ a b, p = (a, b) → Answers (f a b) Q) : Answers (Std.uncurry f p) Q := by
  obtain ⟨a, b⟩ := p
  rw [Std.uncurry_apply_pair]
  exact rest a b rfl

section

variable {TM TE B G C O : Type} {o a b s : sockets.tcp.TcpSockets TM TE B G C O}

/-- The clock is the same, and no mark is taken back. -/
def MarksKept (o s : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  s.now = o.now ∧ (s.touched = false → o.touched = false) ∧ (s.pending = false → o.pending = false)

theorem MarksKept.refl (s : sockets.tcp.TcpSockets TM TE B G C O) : MarksKept s s := ⟨rfl, id, id⟩

theorem MarksKept.trans (first : MarksKept o a) (second : MarksKept a b) : MarksKept o b :=
  ⟨second.1.trans first.1, first.2.1 ∘ second.2.1, first.2.2 ∘ second.2.2⟩

/-- A step that sets `touched`. -/
theorem MarksKept.of_touched {was : Bool} (kept : MarksKept o { s with touched := was }) (set : s.touched = true) :
    MarksKept o s := ⟨kept.1, fun off => (by rw [set] at off; cases off), kept.2.2⟩

/-- A step that sets `pending`. -/
theorem MarksKept.of_pending {was : Bool} (kept : MarksKept o { s with pending := was }) (set : s.pending = true) :
    MarksKept o s := ⟨kept.1, kept.2.1, fun off => (by rw [set] at off; cases off)⟩

end

/-- Closes `MarksKept o x` for a table `x` read out of the records and pairs it was put in, from what is known of the
tables it was made from. -/
macro "clock_same" : tactic => `(tactic| first
  | assumption
  | exact MarksKept.of_touched (by assumption) rfl
  | exact MarksKept.of_pending (by assumption) rfl
  | (intro _; first | assumption | exact MarksKept.of_touched (by assumption) rfl)
  | (dsimp only at * <;> first | assumption | (intro _; assumption)))

/-- Closes `Answers (f ..) Q` for a call `f` whose answers are known. Each such fact adds itself. -/
syntax "clock_known" : tactic

/-- Walks a translated body: every table an answer holds is `MarksKept` from the one named. -/
syntax "clock_run " term:max : tactic

macro_rules
  | `(tactic| clock_run $o) => `(tactic| repeat' (first
      | ((with_reducible refine Answers.ok_of ?_); clock_same)
      | clock_known
      | ((with_reducible refine Answers.pair ?_); intro _ _ same; try subst same)
      | ((with_reducible refine Answers.bind (P := fun (r : sockets.tcp.TcpSockets _ _ _ _ _ _) => MarksKept $o r) ?_ ?_); (focus ((clock_run $o); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : sockets.SocketSet _ _ _ _ _ _ _ _ _ _ _ _) => MarksKept $o r.tcp) ?_ ?_); (focus ((clock_run $o); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.tcp.TcpSockets _ _ _ _ _ _) => MarksKept $o r.2) ?_ ?_); (focus ((clock_run $o); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.SocketSet _ _ _ _ _ _ _ _ _ _ _ _) => MarksKept $o r.2.tcp) ?_ ?_); (focus ((clock_run $o); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : sockets.tcp.TcpSockets _ _ _ _ _ _ × _) => MarksKept $o r.1) ?_ ?_); (focus ((clock_run $o); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.tcp.TcpSockets _ _ _ _ _ _ × _) => MarksKept $o r.2.1) ?_ ?_); (focus ((clock_run $o); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.SocketSet _ _ _ _ _ _ _ _ _ _ _ _ × _) => MarksKept $o r.2.1.tcp) ?_ ?_); (focus ((clock_run $o); done)); intro _ _)
      | ((with_reducible refine Answers.bind (Answers.any _) ?_); intro _ _)
      | split
      | dsimp only))

end StackEffect.ClockKept
