import FictionetLayerTcp.Groups.assemble_Runs
import TcpWork.Keep.Walk

/-! # What a row's plan reads, and the steps that only shrink it

A row's `output.Conn.plan` and `output.Conn.build` take work by four of its
numbers: its SACK scoreboard's and its early runs' lengths, its flight's
length, and, in a synchronized state that plans with `plan_open`, how far
SND.MAX lies past SND.UNA (`openSpan`). `RowWork R E F S` bounds them by the
table places `R`, `E`, `F` and the send buffer's `S` octets (SND.MAX at most
two past the buffer's text: the SYN and the FIN). `Shrinks a b` says the step
from `a` to `b` raises none of the four: a step that keeps them, clears a
table, or leaves the synchronized states. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type}

/-- How far SND.MAX (`mx`) lies past SND.UNA (`una`) in a state that plans
with `plan_open`, `0` in any other. -/
def spanOf : conn.State → Nat → Nat → Nat
  | .Closed, _mx, _una => 0
  | .Listen, _mx, _una => 0
  | .SynSent, _mx, _una => 0
  | .SynReceived, _mx, _una => 0
  | .Established, mx, una => mx - una
  | .FinWait1, mx, una => mx - una
  | .FinWait2, mx, una => mx - una
  | .CloseWait, mx, una => mx - una
  | .Closing, mx, una => mx - una
  | .LastAck, mx, una => mx - una
  | .TimeWait, _mx, _una => 0

theorem spanOf_Closed (mx una : Nat) : spanOf .Closed mx una = 0 := rfl

theorem spanOf_Listen (mx una : Nat) : spanOf .Listen mx una = 0 := rfl

theorem spanOf_SynSent (mx una : Nat) : spanOf .SynSent mx una = 0 := rfl

theorem spanOf_SynReceived (mx una : Nat) : spanOf .SynReceived mx una = 0 := rfl

theorem spanOf_Established (mx una : Nat) : spanOf .Established mx una = mx - una := rfl

theorem spanOf_FinWait1 (mx una : Nat) : spanOf .FinWait1 mx una = mx - una := rfl

theorem spanOf_FinWait2 (mx una : Nat) : spanOf .FinWait2 mx una = mx - una := rfl

theorem spanOf_CloseWait (mx una : Nat) : spanOf .CloseWait mx una = mx - una := rfl

theorem spanOf_Closing (mx una : Nat) : spanOf .Closing mx una = mx - una := rfl

theorem spanOf_LastAck (mx una : Nat) : spanOf .LastAck mx una = mx - una := rfl

theorem spanOf_TimeWait (mx una : Nat) : spanOf .TimeWait mx una = 0 := rfl

theorem spanOf_same (st : conn.State) (mx : Nat) : spanOf st mx mx = 0 := by
  cases st <;> simp [spanOf]

/-- How far SND.MAX lies past SND.UNA in a state that plans with `plan_open`,
`0` in any other. -/
def openSpan (row : conn.Conn B E) : Nat :=
  spanOf row.incarnation.state row.incarnation.send.max.val row.incarnation.send.una.val

/-- The step from `a` to `b` raises none of the numbers a plan reads. -/
def Shrinks (a b : conn.Conn B E) : Prop :=
  b.sacked.len.val ≤ a.sacked.len.val ∧ b.early.len.val ≤ a.early.len.val ∧
    b.flight.len.val ≤ a.flight.len.val ∧ openSpan b ≤ openSpan a

/-- A row whose plan reads numbers within `R`, `E`, `F` places and `S` octets. -/
def RowWork (R E' F S : Nat) (row : conn.Conn B E) : Prop :=
  row.sacked.len.val ≤ R ∧ row.early.len.val ≤ E' ∧ row.flight.len.val ≤ F ∧
    openSpan row ≤ S + 2

theorem Shrinks.refl (a : conn.Conn B E) : Shrinks a a := by
  unfold Shrinks
  omega

theorem Shrinks.trans {a b c : conn.Conn B E} (h1 : Shrinks a b) (h2 : Shrinks b c) :
    Shrinks a c := by
  unfold Shrinks at *
  omega

theorem RowWork.shrink {R E' F S : Nat} {a b : conn.Conn B E} (h : RowWork R E' F S a)
    (hs : Shrinks a b) : RowWork R E' F S b := by
  unfold RowWork Shrinks at *
  omega

/-- A row whose four numbers and state are another's shrinks from it. -/
theorem Shrinks.of_eq {a b : conn.Conn B E} (hs : b.sacked.len = a.sacked.len)
    (he : b.early.len = a.early.len) (hf : b.flight.len = a.flight.len)
    (hst : b.incarnation.state = a.incarnation.state)
    (hm : b.incarnation.send.max = a.incarnation.send.max)
    (hu : b.incarnation.send.una = a.incarnation.send.una) : Shrinks a b := by
  unfold Shrinks openSpan
  rw [hs, he, hf, hst, hm, hu]
  omega

/-- A row whose three tables are no longer than another's, in a state that
does not plan with `plan_open` (here CLOSED), shrinks from it. -/
theorem Shrinks.of_closed {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hst : b.incarnation.state = .Closed) : Shrinks a b := by
  unfold Shrinks openSpan
  rw [hst, spanOf_Closed]
  omega

/-- `Shrinks.of_closed` for a row in LISTEN. -/
theorem Shrinks.of_listen {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hst : b.incarnation.state = .Listen) : Shrinks a b := by
  unfold Shrinks openSpan
  rw [hst, spanOf_Listen]
  omega

/-- A row whose three tables are no longer than another's, with its state,
SND.MAX and SND.UNA, shrinks from it. -/
theorem Shrinks.of_le {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hst : b.incarnation.state = a.incarnation.state)
    (hm : b.incarnation.send.max = a.incarnation.send.max)
    (hu : b.incarnation.send.una = a.incarnation.send.una) : Shrinks a b := by
  unfold Shrinks openSpan
  rw [hst, hm, hu]
  omega

/-- A row with SND.MAX at SND.UNA, its three tables no longer than another's,
shrinks from it: it has nothing outstanding. -/
theorem Shrinks.of_seated {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hm : b.incarnation.send.max = b.incarnation.send.una) : Shrinks a b := by
  unfold Shrinks openSpan
  rw [hm, spanOf_same]
  omega

end fictionet_layer_tcp.Counted

/-- `Shrinks a b` for a step that keeps the four numbers a plan reads, `a`
and `b` read off the goal once the rest of the term has set them (the proof
is elaborated last). -/
macro "shrinks_frame" : term =>
  `(by exact fictionet_layer_tcp.Counted.Shrinks.of_eq rfl rfl rfl rfl rfl rfl)

/-- Close `Shrinks a b` (or a goal that reads it) once `run_walk h` took the
run `h` apart: the answer of a final `pure` put in place, what the callees'
`keep` lemmas say added, a state matched to itself named as the state
(`keep_states`), and the four numbers of each row compared. -/
syntax "keep_close " ident : tactic

macro_rules
  | `(tactic| keep_close $h:ident) => `(tactic| (
    all_goals keep_pure $h:ident
    keep_saturate
    all_goals keep_states
    all_goals first
      | (keep_clear_runs; keep_unfold; omega)
      | (keep_walk_parts
         keep_saturate
         all_goals keep_states
         all_goals keep_clear_runs
         all_goals keep_unfold
         all_goals omega)))
