import Library
import StackProofs.Effect.Sockets.TableKept
import FictionetStack.Groups.sockets_layout_TcpBuffers
import FictionetStack.Groups.sockets_udp_UdpSockets

/-! # What every answer of a run meets, and the walk of a translated body for what it keeps of the TCP table

`Answers x Q`: every answer the run `x` gives meets `Q`. It is read through a bind, through a pair, and at a
returned value, so a fact about a translated function is stated on the call and used where the call stands.

`table_run tcp N` walks a translated body of the stack for one fact: every TCP table an answer holds keeps `N`
(`TableKept`). It reads a call it meets from the fact that call registered with `table_known`, and of a call that
gives back no table it keeps the run. What it cannot close, a table whose host a TCP call changed, it leaves to the
proof. It unfolds nothing: the body it walks is the one the proof unfolded. -/

universe u

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackEffect.Kept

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

/-- An answer is what the run answered. -/
theorem Answers.ran {α : Type u} (x : Result α) : Answers x (fun a => x = ok a) := fun _ ran => ran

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

/-- `?` on a result: the run goes on with the value, or returns the error. -/
theorem Answers.try_ {α E β : Type} {r : core.result.Result α E}
    {g : core.ops.control_flow.ControlFlow (core.result.Result Never E) α → Result β} {Q : β → Prop}
    (go : ∀ a, r = .Ok a → Answers (g (.Continue a)) Q) (fail : ∀ e, r = .Err e → Answers (g (.Break (.Err e))) Q) :
    Answers (Std.bind (core.result.Result.Insts.CoreOpsTry.branch r) g) Q := by
  rcases r with a | e
  · rw [Library.result_branch_ok, Std.bind_ok]; exact go a rfl
  · rw [Library.result_branch_err, Std.bind_ok]; exact fail e rfl

/-- Closes `MarksKept N t` from what is known of the table that `t` differs from in other fields. -/
macro "marks_known" : tactic => `(tactic| first
  | assumption
  | (rename TableKept _ _ _ => kept; exact kept.marks))

/-- Closes `MarksKept N t`, where `t` may set one of the marks. -/
macro "marks_same" : tactic => `(tactic| first
  | marks_known
  | (refine MarksKept.of_touched (was := ?was) ?kept rfl; case kept => marks_known)
  | (refine MarksKept.of_pending (was := ?was) ?kept rfl; case kept => marks_known))

/-- Closes a fact about a table read out of the records and pairs it was put in, from what is known of the tables
it was made from: it has the clock and the marks of `N`, or `N` is kept. -/
macro "table_same" : tactic => `(tactic| first
  | assumption
  | ((try dsimp only [OpenKept] at *) <;> first
    | assumption
    | marks_same
    | (refine TableKept.due ?_ rfl; marks_same)))

/-- Closes `Answers (f ..) Q` for a call `f` whose answers are known. Each such fact adds itself. -/
syntax "table_known" : tactic

/-- Walks a translated body: every table an answer holds keeps `N`. A table that is marked is due. -/
syntax "table_run " term:max term:max : tactic

macro_rules
  | `(tactic| table_run $tcp $N) => `(tactic| repeat' (first
      | ((with_reducible refine Answers.ok_of ?_); table_same)
      | table_known
      | ((with_reducible refine Answers.try_ ?_ ?_) <;> (intro _ same; subst same))
      | ((with_reducible refine Answers.pair ?_); intro _ _ same; try subst same)
      | ((with_reducible refine Answers.bind (P := fun (r : sockets.tcp.TcpSockets _ _ _ _ _ _) => TableKept $tcp $N r) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : sockets.SocketSet _ _ _ _ _ _ _ _ _ _ _ _) => TableKept $tcp $N r.tcp) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : core.result.Result fictionet_interface_streams.tcp.TcpName _ × sockets.tcp.TcpSockets _ _ _ _ _ _) => OpenKept $tcp $N r) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.tcp.TcpSockets _ _ _ _ _ _) => TableKept $tcp $N r.2) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.SocketSet _ _ _ _ _ _ _ _ _ _ _ _) => TableKept $tcp $N r.2.tcp) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : sockets.tcp.TcpSockets _ _ _ _ _ _ × _) => TableKept $tcp $N r.1) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.tcp.TcpSockets _ _ _ _ _ _ × _) => TableKept $tcp $N r.2.1) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (P := fun (r : _ × sockets.SocketSet _ _ _ _ _ _ _ _ _ _ _ _ × _) => TableKept $tcp $N r.2.1.tcp) ?_ ?_); (focus ((table_run $tcp $N); done)); intro _ _)
      | ((with_reducible refine Answers.bind (Answers.ran _) ?_); intro _ _)
      | dsimp only
      | split
      | (with_reducible refine Answers.ok_of ?_)))

end StackEffect.Kept
