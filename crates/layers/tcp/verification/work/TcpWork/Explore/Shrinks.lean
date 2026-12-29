import TcpWork.Explore.Basic

/-! # What a row's plan reads, and the steps that only shrink it

A row's `output.Conn.plan` and `output.Conn.build` take work by four of its
numbers: its SACK scoreboard's and its early runs' lengths, its flight's
length, and, in a synchronized state that plans with `plan_open`, how far
SND.NXT lies past SND.UNA (`openSpan`). `RowWork R E F S` bounds them by the
table places `R`, `E`, `F` and the send buffer's `S` octets (SND.NXT at most
two past the buffer's text: the SYN and the FIN). `Shrinks a b` says the step
from `a` to `b` raises none of the four: it grows no table (`Grows a b 0 0 0`)
and raises no open span. A step that keeps them, clears a table, or leaves the
synchronized states shrinks; `Shrinks.grows` gives the `Grows` a walk reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type _}

/-- How far SND.NXT (`nx`) lies past SND.UNA (`una`) in a state that plans
with `plan_open`, `0` in any other. -/
def spanOf : conn.State → Nat → Nat → Nat
  | .Closed, _nx, _una => 0
  | .Listen, _nx, _una => 0
  | .SynSent, _nx, _una => 0
  | .SynReceived, _nx, _una => 0
  | .Established, nx, una => nx - una
  | .FinWait1, nx, una => nx - una
  | .FinWait2, nx, una => nx - una
  | .CloseWait, nx, una => nx - una
  | .Closing, nx, una => nx - una
  | .LastAck, nx, una => nx - una
  | .TimeWait, _nx, _una => 0

theorem spanOf_Closed (nx una : Nat) : spanOf .Closed nx una = 0 := rfl

theorem spanOf_Listen (nx una : Nat) : spanOf .Listen nx una = 0 := rfl

theorem spanOf_SynSent (nx una : Nat) : spanOf .SynSent nx una = 0 := rfl

theorem spanOf_SynReceived (nx una : Nat) : spanOf .SynReceived nx una = 0 := rfl

theorem spanOf_Established (nx una : Nat) : spanOf .Established nx una = nx - una := rfl

theorem spanOf_FinWait1 (nx una : Nat) : spanOf .FinWait1 nx una = nx - una := rfl

theorem spanOf_FinWait2 (nx una : Nat) : spanOf .FinWait2 nx una = nx - una := rfl

theorem spanOf_CloseWait (nx una : Nat) : spanOf .CloseWait nx una = nx - una := rfl

theorem spanOf_Closing (nx una : Nat) : spanOf .Closing nx una = nx - una := rfl

theorem spanOf_LastAck (nx una : Nat) : spanOf .LastAck nx una = nx - una := rfl

theorem spanOf_TimeWait (nx una : Nat) : spanOf .TimeWait nx una = 0 := rfl

theorem spanOf_same (st : conn.State) (nx : Nat) : spanOf st nx nx = 0 := by
  cases st <;> simp [spanOf]

/-- How far SND.NXT lies past SND.UNA in a state that plans with `plan_open`,
`0` in any other. -/
def openSpan (row : conn.Conn B E) : Nat :=
  spanOf row.incarnation.state row.incarnation.send.next.val row.incarnation.send.una.val

/-- The step from `a` to `b` raises none of the numbers a plan reads: it
grows no table and raises no open span. -/
def Shrinks (a b : conn.Conn B E) : Prop :=
  Grows a b 0 0 0 ∧ openSpan b ≤ openSpan a

/-- A row whose plan reads numbers within `R`, `E`, `F` places and `S` octets. -/
def RowWork (R E' F S : Nat) (row : conn.Conn B E) : Prop :=
  row.sacked.len.val ≤ R ∧ row.early.len.val ≤ E' ∧ row.flight.len.val ≤ F ∧
    openSpan row ≤ S + 2

/-- A step that shrinks grows no table. -/
theorem Shrinks.grows {a b : conn.Conn B E} (h : Shrinks a b) : Grows a b 0 0 0 := h.1

theorem Shrinks.refl (a : conn.Conn B E) : Shrinks a a := by
  unfold Shrinks Grows
  omega

theorem Shrinks.trans {a b c : conn.Conn B E} (h1 : Shrinks a b) (h2 : Shrinks b c) :
    Shrinks a c := by
  unfold Shrinks Grows at *
  omega

theorem RowWork.shrink {R E' F S : Nat} {a b : conn.Conn B E} (h : RowWork R E' F S a)
    (hs : Shrinks a b) : RowWork R E' F S b := by
  unfold RowWork Shrinks Grows at *
  omega

/-- A row whose four numbers and state are another's shrinks from it. -/
theorem Shrinks.of_eq {a b : conn.Conn B E} (hs : b.sacked.len = a.sacked.len)
    (he : b.early.len = a.early.len) (hf : b.flight.len = a.flight.len)
    (hst : b.incarnation.state = a.incarnation.state)
    (hm : b.incarnation.send.next = a.incarnation.send.next)
    (hu : b.incarnation.send.una = a.incarnation.send.una) : Shrinks a b := by
  unfold Shrinks Grows openSpan
  rw [hs, he, hf, hst, hm, hu]
  omega

/-- A row shrinks as one with its four numbers and state does. -/
theorem Shrinks.of_same {a b c : conn.Conn B E} (h : Shrinks b c) (hs : b.sacked.len = a.sacked.len)
    (he : b.early.len = a.early.len) (hf : b.flight.len = a.flight.len)
    (hst : b.incarnation.state = a.incarnation.state)
    (hm : b.incarnation.send.next = a.incarnation.send.next)
    (hu : b.incarnation.send.una = a.incarnation.send.una) : Shrinks a c :=
  (Shrinks.of_eq hs he hf hst hm hu).trans h

/-- A row whose three tables are no longer than another's, in a state that
does not plan with `plan_open` (here CLOSED), shrinks from it. -/
theorem Shrinks.of_closed {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hst : b.incarnation.state = .Closed) : Shrinks a b := by
  unfold Shrinks Grows openSpan
  rw [hst, spanOf_Closed]
  omega

/-- `Shrinks.of_closed` for a row in LISTEN. -/
theorem Shrinks.of_listen {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hst : b.incarnation.state = .Listen) : Shrinks a b := by
  unfold Shrinks Grows openSpan
  rw [hst, spanOf_Listen]
  omega

/-- A row whose three tables are no longer than another's, with its state,
SND.NXT and SND.UNA, shrinks from it. -/
theorem Shrinks.of_le {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hst : b.incarnation.state = a.incarnation.state)
    (hm : b.incarnation.send.next = a.incarnation.send.next)
    (hu : b.incarnation.send.una = a.incarnation.send.una) : Shrinks a b := by
  unfold Shrinks Grows openSpan
  rw [hst, hm, hu]
  omega

/-- A row with SND.NXT at SND.UNA, its three tables no longer than another's,
shrinks from it: it has nothing outstanding. -/
theorem Shrinks.of_seated {a b : conn.Conn B E} (hs : b.sacked.len.val ≤ a.sacked.len.val)
    (he : b.early.len.val ≤ a.early.len.val) (hf : b.flight.len.val ≤ a.flight.len.val)
    (hm : b.incarnation.send.next = b.incarnation.send.una) : Shrinks a b := by
  unfold Shrinks Grows openSpan
  rw [hm, spanOf_same]
  omega

end fictionet_layer_tcp.Counted

/-- `Shrinks a b` for a step that keeps the four numbers a plan reads, `a`
and `b` read off the goal once the rest of the term has set them (the proof
is elaborated last). -/
macro "shrinks_frame" : term =>
  `(by exact fictionet_layer_tcp.Counted.Shrinks.of_eq rfl rfl rfl rfl rfl rfl)
