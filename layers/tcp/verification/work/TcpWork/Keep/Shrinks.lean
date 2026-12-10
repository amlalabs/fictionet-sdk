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

variable {B E : Type _}

/-- How far SND.MAX lies past SND.UNA in a state that plans with `plan_open`,
`0` in any other. -/
def openSpan (row : conn.Conn B E) : Nat :=
  match row.incarnation.state with
  | .Established | .FinWait1 | .FinWait2 | .CloseWait | .Closing | .LastAck =>
    row.incarnation.send.max.val - row.incarnation.send.una.val
  | _ => 0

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

end fictionet_layer_tcp.Counted

/-- Close `Shrinks a b` (or a goal that reads it) once `run_walk h` took the
run `h` apart: the answer of a final `pure` put in place, what the callees'
`keep` lemmas say added, and the four numbers of each row compared. When that
is not enough, every other run is taken apart too (`keep_walk_all`). -/
syntax "keep_close " ident : tactic

macro_rules
  | `(tactic| keep_close $h:ident) => `(tactic| (
    all_goals (first
      | obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok $h:ident
      | obtain ⟨rfl, -⟩ := Counted.run_pure_ok $h:ident
      | skip)
    keep_saturate
    all_goals first
      | (simp only [fictionet_layer_tcp.Counted.Shrinks, fictionet_layer_tcp.Counted.openSpan,
          fictionet_layer_tcp.Counted.RowWork] at *; omega)
      | (keep_walk_all
         keep_saturate
         all_goals (simp_all only [fictionet_layer_tcp.Counted.Shrinks,
           fictionet_layer_tcp.Counted.openSpan, fictionet_layer_tcp.Counted.RowWork]; try omega)
         all_goals scalar_tac)))
