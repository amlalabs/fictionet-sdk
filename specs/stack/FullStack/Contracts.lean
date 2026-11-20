module
public import Stack
@[expose] public section

/-! The inputs of the full-stack theorem (HTTP/1.1 on TCP on IP), by name.

The tower is four translated machines, bottom to top: `Ip`, the TCP/IP seam,
`Tcp` and `Http1Host`. Each is written in its neighbor's vocabulary, so
every join is the identity (`same`). `stack_refines` is applied three times.

Nothing here names a machine. A `Machine` is the five things a lane hands
over; `Machine.Proved` is what the lane owes about them; a `Boundary` is the
rank of one join and when two configurations agree; `Boundary.Proved` is what
the agreement unit owes about it. `Tower.lean` states the composed theorems
over any four machines and three boundaries, so the package builds before any
lane lands. A composed theorem is counted only when every input below is
supplied by `exact` with a lane's theorem and `#print axioms` shows the three
standard axioms.

The inputs, and who owes each:

| Input | Owed by |
|---|---|
| `ip : Machine`, `ip.Proved` (`starts`, `refines`, `laws`, `progress`) | IP lane: I1b (`starts`, `refines`), I15 (`laws`, `progress`) |
| `seam : Machine`, `seam.Proved` | X1 (the machine), X2 (`starts`, `refines`), A1 item 2 (`laws`, `progress`) |
| `tcp : Machine`, `tcp.Proved` | H4 |
| `http : Machine`, `http.Proved` | Q1 (the machine), Q2 (`starts`, `refines`), with P0's assembly |
| `b₁ : Boundary ip seam` (`Agree`, `joint`) | C1 (`joint`), A1 (`Agree`) |
| `b₁.Proved` (`fitUp`, `fitDown`, `free`) | A1 items 3 and 4 |
| `b₂ : Boundary (ip.stack seam b₁) tcp` | C1 (`joint`, over the pair's states), A1 (`Agree`) |
| `b₂.Proved` | A1 items 3 and 4; `free` through `free_over_pair` (`Pair.lean`) |
| `b₃ : Boundary ((ip.stack seam b₁).stack tcp b₂) http` | C1 (`joint`), A2 (`Agree`) |
| `b₃.Proved` | A2 items 3 and 4; `free` through `free_over_pair` |
| `split`, `agree` (`Tower.lean`) | S2: one tower configuration, split into the four |
| `seamUdp`, `udp : Machine`, their `Proved` | X2 (the UDP face), U4 |
| `u₁ : Boundary ip seamUdp`, `u₂ : Boundary (ip.stack seamUdp u₁) udp`, their `Proved` | C1 (`joint`), A3 |
-/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace FullStack

open Machines

/-- One machine of a tower, as its lane hands it over: the translated
instances, the translated constructor (it may refuse a configuration), the
spec for each configuration, the relation between the translated state and
the spec's, and which configurations are valid. -/
structure Machine (Cfg S A B U W D : Type) where
  layer : Layer S B U W D
  new : Cfg → Result (Option S)
  spec : Cfg → Spec A B U W D
  R : S → A → Prop
  Valid : Cfg → Prop

/-- What a lane owes about its machine. `starts` is over every
configuration: the constructor returns, and refuses only an invalid one. The
other three are owed for valid configurations only. -/
structure Machine.Proved {Cfg S A B U W D : Type} (m : Machine Cfg S A B U W D) : Prop where
  starts : Starts m.new m.spec m.R m.Valid
  refines : ∀ cfg, m.Valid cfg → Refines m.layer (m.spec cfg) m.R
  laws : ∀ cfg, m.Valid cfg → (m.spec cfg).Laws
  progress : ∀ cfg, m.Valid cfg → (m.spec cfg).Progress

/-- The join of a lower and an upper machine that speak the same vocabulary.
`Agree` says when the two configurations describe one host (for the TCP/IP
seam: its view of IP is built from the configuration IP was built from).
`joint` is the rank under which the two machines' back-and-forth ends. It is
data that `Spec.stack` is built from, so it is given for every pair of
configurations. -/
structure Boundary {C₁ C₂ L U A₁ A₂ B X Y D Uo W : Type}
    (l : Machine C₁ L A₁ B X Y D) (u : Machine C₂ U A₂ X Uo W Y) where
  Agree : C₁ → C₂ → Prop
  joint : ∀ c₁ c₂, Joint (l.spec c₁) (u.spec c₂) id id

/-- What an agreement unit owes about a join, for valid configurations that
agree. `fitUp` and `fitDown`: what each machine guarantees its neighbor is
what the neighbor assumes. `free`: the two never wait on each other with
nothing else able to clear them. -/
structure Boundary.Proved {C₁ C₂ L U A₁ A₂ B X Y D Uo W : Type}
    {l : Machine C₁ L A₁ B X Y D} {u : Machine C₂ U A₂ X Uo W Y} (b : Boundary l u) :
    Prop where
  fitUp : ∀ c₁ c₂, l.Valid c₁ → u.Valid c₂ → b.Agree c₁ c₂ →
    ∀ tr, (l.spec c₁).GuaranteesUp tr → (u.spec c₂).AssumesBelow (tr.map id)
  fitDown : ∀ c₁ c₂, l.Valid c₁ → u.Valid c₂ → b.Agree c₁ c₂ →
    ∀ tr, (u.spec c₂).GuaranteesDown tr → (l.spec c₁).AssumesAbove (tr.map id)
  free : ∀ c₁ c₂, l.Valid c₁ → u.Valid c₂ → b.Agree c₁ c₂ →
    (l.spec c₁).Free (u.spec c₂) id id

/-! ## The identity join -/

/-- The adapter type of a join that changes nothing: `Convert` between equal
types, which is what `Stack::new` builds. -/
abbrev Same (X Y : Type) := stack.Convert X X Y Y

/-- Its translated instance, from the standard `From` of a type to itself. -/
abbrev same (X Y : Type) : stack.Adapter (Same X Y) X X Y Y :=
  stack.Convert.Insts.Fictionet_coreStackAdapter (core.convert.FromSame X)
    (core.convert.FromSame Y) (stack.Part.Blanket (stack.Up X)) (stack.Part.Blanket (stack.Down Y))

/-- The identity join is the identity both ways. This input is discharged
here, for every boundary of the tower. -/
theorem same_refines (X Y : Type) : AdapterRefines (same X Y) id id :=
  convert_refines (convert_same X) (convert_same Y) (part_same _) (part_same _)

#print axioms same_refines

end FullStack
