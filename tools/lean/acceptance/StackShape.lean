import Lean
import RfcAcceptanceCore

/-! # The shape of a top theorem: `#stack_shape`

`#rfc_acceptance` checks what a statement is made of: which constants, and
that it can fail. It does not check the statement's form. A hypothesis on an
arriving packet, or on the layer's own state, passes it when written as a
`notation` over RFC spec constants, since a notation leaves no constant; and
so does a conclusion of hand-written clauses with antecedents of their own,
or an API that admits only some calls. `#stack_shape` checks the form (checks B and C).
`crates/base/core/verification/README.md`, "The shape of a top theorem", says how to use
it.

`#stack_shape t (starts := s₁ s₂ …)` refuses `t`, listing every check it
fails, unless all of these hold. Before any check, every definition of the
statement written outside an RFC spec, a translation, Aeneas's library,
Lean's core and `core/verification` is unfolded (the acceptance file's own
package, and any other package), and every `let` is substituted; a notation
is already gone when the statement is elaborated. So a hypothesis hidden in
a notation, a local `def` or `abbrev` is checked as written out.

* **B1, the hypotheses.** Of the statement's binders, the only
  propositions, and the only data whose type carries a proof about its
  arguments (`{s // P s}`, `Fin n`, a structure with a proof field over its
  parameters), are listed below. A data type of Aeneas's library is a
  Rust type, not an assumption: `UScalar`, `IScalar`, `Array`, `Slice`
  and `Vec` carry only their own representation invariant (`Slice`'s
  bound on its own length), and the proof in a value written in a type
  (`6#usize` in `Std.Array U8 6#usize`, `UScalar.ofNat 6 h`) is that
  invariant: a proof given to a library function whose result is such a
  type, of a proposition about the data that value is built from. So a
  binder of such a type, or of a translated structure or enum applied to
  them, is data. Any other proof in a binder's type counts, and the
  binders that are hypotheses are:
  - exactly one constructor answer, `new a₁ … aₙ = ok (some s₀)` or
    `new a₁ … aₙ = ok s₀`, where `new` is a function of an Aeneas
    translation and `a₁ … aₙ` (the configuration) and `s₀` (the start
    state) are binders; the related state may also be reached by a chain of
    translated calls of the same translation, each taking the previously
    built state. An optional call has identity in the absent case and the
    translated call in the present case, both reaching the related state;
  - lawfulness of the storage the user supplies: an application of one of
    `storageForms`, forms of `core/verification`, each of whose arguments is
    a binder the constructor or the form's layers take, never `s₀`, or a
    field of one: a term written in place could make the law false of every
    storage. `GrowsLawful` is for `growingFields` only;
  - liveness: an application of one of `livenessForms`, forms of
    `core/verification`, that does not name `s₀`.
  Any other is refused with its binder's name and its text: one on the
  start state, an input, a call, the configuration or a parameter.
* **B2, a configuration the constructor accepts.** Each theorem `sᵢ` states
  `∃ s, new c₁ … cₙ = ok (some s)` for the same `new` and a configuration
  with no free variable (name the default configuration and the bench's),
  and rests on the foundations alone. At least one is named.
* **B3, every configuration.** A literal given as a value to the form, to a
  function of a translation, to an RFC spec or to any part of the value
  built there (a structure, a tuple, a list, a function) fixes a value of
  the configuration and is refused. A literal stands only as a bound: an
  operand of `≤`, `<`, `≥` or `>` (or a sum, maximum or minimum in one), or
  a parameter the form uses only as one (`MeetsRfc`'s `bound`; the stack
  form's `b₁ … b₄`, which it passes only to its layers' `MeetsRfc` and to
  the sum that bounds the stack's lengths). Types, instances and proofs are not values. Each
  of the constructor's arguments is a binder or a trait-impl dictionary:
  a closed term of a trait's type (a structure Aeneas wrote with the
  trait's `Self` as a parameter and only methods, associated constants and
  other dictionaries as fields) built from impl constants Aeneas wrote,
  applied to types and such dictionaries only. Rust's monomorphisation
  fixes a dictionary, as it fixes a type argument. Any other argument, a
  configuration constant or structure, a number, a dictionary written in
  place or an impl constant given a value (a size), fixes the
  configuration and is refused.
* **C1, the form.** After the binders, the conclusion is
  `∃ Rel, Rel s₀ [] [] ∧ F …` where `F` is one of `forms`, a form of
  `core/verification` (a layer's `MeetsRfc`, or the four-layer stack's
  `StackMeetsRfc`), with the existential relation as its relation: one
  designated form, not clauses written by hand, so no antecedent can carry a
  hypothesis into the conclusion. Before `F` may stand one of `clauseForms`,
  `C m s₀ Rel`, on a binder `m` that a layer of the form takes, the same `s₀`
  and the same `Rel`: it says more of the form's relation. Each layer the form takes is an instance
  of an Aeneas translation, its API's call runs a function of a translation, and
  no argument but the relation names the start state `s₀`: the RFC spec is
  a function of the configuration, not read off the code's state.
* **C2, the API.** Every `Api` the form takes admits every call: `admits`
  reduces to `True` under its binders.
* **C3, the reading.** Every `Reading` the form takes is a constant of an
  RFC spec or of `core/verification` (where `rfc-form` reads the RFC specs
  as `Rfc`, and `Reading.id`), never one written at the theorem. (An `rfc/`
  package cannot name a translated record type, so a reading of the
  translation's records is shared and pinned in `core/verification`.)
* **C4, nothing ruled out.** No relation the form takes reduces to `False`
  under its binders (a `back` or `backUp` of `fun _ _ => False` rules out
  every refusal instead of checking it); the readings' `up` and `down` do
  not reduce to `False`; and the type of the API's calls has a value (not
  `Empty`, or another type with no constructor, as `Api.none` has).

`#stack_shape` is not `#rfc_acceptance`: a top theorem passes both.
-/

open Lean Elab Command Meta

namespace StackShape

open RfcAcceptance

/-- The forms a top theorem may conclude with: `∃ Rel, Rel s₀ [] [] ∧ F …`:
a layer's (`MeetsRfc`), or the four-layer stack's (`StackMeetsRfc`,
`core/verification/proofs/StackForm.lean`), whose relation relates the stack's
state to its log and to what crossed its two outer sides. -/
def forms : Array Name := #[`Machines.Calls.MeetsRfc, `Machines.Calls.StackMeetsRfc]

/-- The forms a hypothesis on the storage the user supplies may take. -/
def storageForms : Array Name :=
  #[`Machines.Storage.SliceLawful, `Machines.Storage.RowsLawful, `Machines.Storage.GrowsLawful, `PoolProofs.Lawful]

/-- `GrowsLawful` is for these fields of one memory only: no other storage of a top theorem grows. -/
def growingFields : Array Name :=
  #[`fictionet_layer_ip.memory.Memory.MESSAGE_BYTES_GROW,
    `fictionet_layer_ip.memory.Memory.coreconvertAsRefSelf_MessageBytesSliceU8Inst,
    `fictionet_layer_ip.memory.Memory.more_message_bytes]

/-- The clauses that may stand beside the form: `∃ Rel, Rel s₀ [] [] ∧ C m s₀ Rel ∧ F …`. Each says more of the relation
of the form, and is about the storage `m`, the start state and that relation, in this order. -/
def clauseForms : Array Name := #[`Ip.Calls.LossesRefused]

/-- The forms a liveness hypothesis may take: the caller polled on time.
The proposal's `Driven` is not in `core/verification` yet, so no theorem
can use it until it is. -/
def livenessForms : Array Name := #[`Machines.Calls.Driven]

/-- A short form of an expression for a message: one line, at most `width`
characters. -/
def short (e : Expr) (width : Nat := 120) : MetaM String := do
  let text := (← ppExpr e).pretty 100000
  let text := " ".intercalate (text.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (· ≠ ""))
  return if text.length > width then (text.take width).toString ++ " …" else text

/-- Whether `c` is a constant of `core/verification` (or a package under it). -/
def framework (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  if (← getEnv).find? c |>.isNone then return false
  return (← constSource ctx c) == .framework

/-- Whether `c` is a function or instance of an Aeneas translation. -/
def translated (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  if (← getEnv).find? c |>.isNone then return false
  return (← constSource ctx c) matches .translation true _

/-- `e` with every definition written outside an RFC spec, a translation,
Aeneas's library, Lean's core and `core/verification` unfolded, and every
`let` substituted. -/
def unfoldLocal (ctx : RfcAcceptance.Context) (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  let e ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c ls =>
      match (← getEnv).find? c with
      | some (.defnInfo d) =>
        match ← constSource ctx c with
        | .own | .other _ =>
          return .visit ((d.value.instantiateLevelParams d.levelParams ls).beta x.getAppArgs)
        | _ => return .continue
      | _ => return .continue
    | _ => return .continue)
  Core.betaReduce (← zetaReduce e)

/-- Whether `t` is a type, or a family of types or propositions. -/
def isTypeLike (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ b => return b.isSort

/-- Whether a value of the inductive type `c` carries a proof: it has a
constructor with a proof field. For a type of Lean's core, Aeneas's library
or a translation, only a proof about the type's parameters counts (`Fin n`'s
`isLt`, `Subtype`'s `property`); `Slice`'s bound on its own length is how
the library represents a slice. For any other type, every proof field
counts. -/
def carriesField (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  let some (.inductInfo i) := (← getEnv).find? c | return false
  let representation := (← constSource ctx c) matches .leanCore | .library | .translation ..
  for k in i.ctors do
    let some info := (← getEnv).find? k | continue
    let found ← forallTelescope info.type fun ys _ => do
      let params := ys.extract 0 i.numParams
      for y in ys.extract i.numParams ys.size do
        let yt ← inferType y
        if ← isProp yt then
          if !representation || params.any (fun p => yt.containsFVar p.fvarId!) then return true
      return false
    if found then return true
  return false

/-- Whether `t` is the type of a type or a family of types (not of a
proposition or a predicate). -/
def isTypeFamily (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ b => return b.isSort && !b.isProp

/-- Whether `c` is a constant Aeneas wrote: in a module of a translation
that Aeneas generated, or in Aeneas's library. -/
def byAeneas (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  if (← getEnv).find? c |>.isNone then return false
  return (← constSource ctx c) matches .translation true _ | .library

mutual

/-- Whether the structure `c` is a trait as Aeneas translates one: a
structure Aeneas wrote, with an explicit parameter that is a type (the
trait's `Self`), whose every field is a method or an associated constant
(a function, or a `Result`, as Aeneas translates a function of no
arguments) or the dictionary of another trait (a supertrait or a bound).
A structure translated from a Rust `struct` has a field of data, so it is
not one. -/
partial def traitStructure (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  let env ← getEnv
  unless isStructure env c do return false
  unless ← byAeneas ctx c do return false
  let some (.inductInfo i) := env.find? c | return false
  let [k] := i.ctors | return false
  let some info := env.find? k | return false
  -- The structure's own type says which parameters are explicit (its
  -- constructor takes them all implicitly).
  let self ← forallBoundedTelescope i.type i.numParams fun ps _ =>
    ps.anyM fun p => do
      return (← p.fvarId!.getBinderInfo).isExplicit && (← isTypeFamily (← inferType p))
  unless self do return false
  forallTelescope info.type fun ys _ => do
    for y in ys.extract i.numParams ys.size do
      unless ← traitField ctx (← inferType y) do return false
    return true

/-- Whether a field of type `t` is one a trait has: a method, an associated
constant, or another trait's dictionary. -/
partial def traitField (ctx : RfcAcceptance.Context) (t : Expr) : MetaM Bool := do
  let t ← whnfR t
  if t.isForall then return true
  match t.getAppFn with
  | .const c _ => return c == `Aeneas.Std.Result || (← traitStructure ctx c)
  | _ => return false

end

/-- Whether the structure `c` is a data type of Aeneas's library: a
structure of the library, not a trait, whose values carry no proof about
its parameters (`carriesField`). `UScalar` and `IScalar` (a bit vector),
`Array` (a `ListN` of length `n.val`), `Slice` (a `ListN` and the bound
`leng ≤ Usize.max` on its own length) and `Vec` (a `Slice`) are. -/
def libraryData (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  unless isStructure (← getEnv) c do return false
  unless (← constSource ctx c) == .library do return false
  if ← traitStructure ctx c then return false
  return !(← carriesField ctx c)

/-- Whether the `i`-th argument of an application of `f` is the proof of a
representation invariant: `f` is a constant of Aeneas's library whose
declared result is a library data type (`libraryData`), and its `i`-th
parameter is a proposition about the parameters before it that are data,
the condition for those to be a value of that type (`UScalar.ofNat x h`
in `6#usize`, `h : x ≤ UScalar.cMax ty`; `Array.from l h`,
`h : l.length = n.val`; `Slice.mk leng list bound`). A proof given to any
other function, or to a parameter that states nothing about the data the
value is built from, is not one. -/
def invariantArgument (ctx : RfcAcceptance.Context) (f : Expr) (i : Nat) : MetaM Bool := do
  let .const c ls := f | return false
  unless (← constSource ctx c) == .library do return false
  let some info := (← getEnv).find? c | return false
  forallTelescope (info.instantiateTypeLevelParams ls) fun ps r => do
    let some p := ps[i]? | return false
    let pt ← inferType p
    unless ← isProp pt do return false
    let .const result _ := (← whnfR r).getAppFn | return false
    unless ← libraryData ctx result do return false
    (ps.extract 0 i).anyM fun q => do
      return pt.containsFVar q.fvarId! && !(← isTypeFamily (← inferType q))

/-- Whether the type `t` carries a proposition: it has a proposition or a
predicate as an argument somewhere, or a type whose values carry a proof
(`carriesField`). A proof inside `t` is checked as written, except the
proof of a representation invariant of a library data type
(`invariantArgument`, the bound in `Std.Array U8 6#usize`): it is how the
library writes a value of that type, not an assumption. -/
partial def carriesProof (ctx : RfcAcceptance.Context) (t : Expr) : MetaM Bool := do
  match t with
  | .mdata _ b => carriesProof ctx b
  | .forallE n d b bi =>
    if ← carriesProof ctx d then return true
    withLocalDecl n bi d fun x => carriesProof ctx (b.instantiate1 x)
  | .lam n d b bi => withLocalDecl n bi d fun x => carriesProof ctx (b.instantiate1 x)
  | .app .. =>
    if let .const c _ := t.getAppFn then
      if ← carriesField ctx c then return true
    let args := t.getAppArgs
    for i in [0:args.size] do
      let a := args[i]!
      let ta ← inferType a
      if ← isProp a then return true
      if ← forallTelescope ta fun _ r => return r.isProp then return true
      if (← isProp ta) && (← invariantArgument ctx t.getAppFn i) then continue
      if ← carriesProof ctx a then return true
    return false
  | .const c _ => carriesField ctx c
  | _ => return false

/-- Whether `e` is a type, an instance or a proof: not a value. A
proposition or a relation is a value. -/
def notValue (e : Expr) : MetaM Bool := do
  try
    let t ← inferType e
    if ← isTypeFamily t then return true
    if (← isClass? t).isSome then return true
    isProp t
  catch _ => return true

/-- Whether `e` is a literal: a raw natural number or `OfNat.ofNat`. -/
def isLiteral (e : Expr) : Bool :=
  e matches .lit (.natVal _) || e.isAppOfArity ``OfNat.ofNat 3

/-- Whether `e` is an order: `≤`, `<`, `≥` or `>`. -/
def isOrder (e : Expr) : Bool :=
  (e.isAppOf ``LE.le || e.isAppOf ``LT.lt || e.isAppOf ``GE.ge || e.isAppOf ``GT.gt) &&
    e.getAppNumArgs == 4

/-- Check B3 on a value: each value in it built on a literal (the
application whose argument is the literal), except an order, whose operands
are bounds. Types, instances and proofs inside are not values. -/
partial def literals (e : Expr) : StateT (Array String) MetaM Unit := do
  if isLiteral e then
    let text ← short e 80
    modify (·.push text)
    return
  match e with
  | .mdata _ b => literals b
  | .lam n d b bi => withLocalDecl n bi d fun x => literals (b.instantiate1 x)
  | .forallE n d b bi =>
    if ← isProp d then literals d
    withLocalDecl n bi d fun x => literals (b.instantiate1 x)
  | .proj _ _ b => literals b
  | .app .. =>
    if isOrder e then return
    let mut fixed := false
    for a in e.getAppArgs do
      if ← notValue a then continue
      if isLiteral a then fixed := true
      else literals a
    if fixed then
      let text ← short e 80
      modify (·.push text)
  | _ => pure ()

mutual

/-- Whether `x`, an operand of an order or an argument a form uses only as a
bound, uses `p` only as a bound: `p` itself, a sum, maximum or minimum of
such operands, or an expression that uses `p` only as a bound. -/
partial def boundOperand (known : NameMap (Array Bool)) (p : FVarId) (x : Expr) : Bool :=
  x == .fvar p ||
    (match x.getAppFn with
      | .const c _ =>
        (c == ``HAdd.hAdd || c == ``Max.max || c == ``Min.min) && x.getAppNumArgs ≥ 2 &&
          (x.getAppArgs.extract 0 (x.getAppNumArgs - 2)).all (onlyAsBound known p) &&
          boundOperand known p (x.getArg! (x.getAppNumArgs - 2)) &&
          boundOperand known p (x.getArg! (x.getAppNumArgs - 1))
      | _ => false) ||
    onlyAsBound known p x

/-- Whether every occurrence of `p` in `e` is an operand of an order, or an
argument of a form in `known` that the form uses only as a bound (its mask
from `boundParams`). -/
partial def onlyAsBound (known : NameMap (Array Bool)) (p : FVarId) (e : Expr) : Bool :=
  match e with
  | .fvar q => q != p
  | .mdata _ b => onlyAsBound known p b
  | .proj _ _ b => onlyAsBound known p b
  | .lam _ d b _ | .forallE _ d b _ => onlyAsBound known p d && onlyAsBound known p b
  | .letE _ t v b _ => onlyAsBound known p t && onlyAsBound known p v && onlyAsBound known p b
  | .app .. =>
    let args := e.getAppArgs
    let order := e.isAppOf ``LE.le || e.isAppOf ``LT.lt || e.isAppOf ``GE.ge || e.isAppOf ``GT.gt
    if order && args.size == 4 then
      onlyAsBound known p args[0]! && onlyAsBound known p args[1]! &&
        boundOperand known p args[2]! && boundOperand known p args[3]!
    else
      let mask := match e.getAppFn with
        | .const c _ => known.find? c
        | _ => none
      onlyAsBound known p e.getAppFn &&
        (args.zipIdx.all fun (a, i) =>
          if mask.any (·.getD i false) then boundOperand known p a else onlyAsBound known p a)
  | _ => true

end

/-- The parameters (by position) that the inductive form `f` uses only as
an operand of an order, or passes only where another form of
`core/verification` uses its argument only as one (the stack form passes
each layer's bound to that layer's `MeetsRfc`), in every constructor field.
`depth` bounds how far the forms it names are followed. -/
partial def boundParamsAt (depth : Nat) (f : Name) : MetaM (Array Bool) := do
  let env ← getEnv
  let some (.inductInfo i) := env.find? f | return #[]
  let mut known : NameMap (Array Bool) := {}
  if depth > 0 then
    for k in i.ctors do
      let some info := env.find? k | continue
      for c in info.type.getUsedConstants do
        if c == f || known.contains c then continue
        if let some (.inductInfo j) := env.find? c then
          if isStructure env c && j.numParams > 0 && c.getPrefix == f.getPrefix then
            known := known.insert c (← boundParamsAt (depth - 1) c)
  let mut out : Array Bool := Array.replicate i.numParams true
  for k in i.ctors do
    let some info := env.find? k | continue
    let marks ← forallTelescope info.type fun ys _ => do
      let rest ← ys.extract i.numParams ys.size |>.mapM fun y => inferType y
      return (ys.extract 0 i.numParams).map fun p => rest.all (onlyAsBound known p.fvarId!)
    out := (out.zip marks).map fun (a, b) => a && b
  return out

/-- The parameters (by position) that the inductive form `f` uses only as
a bound, in every constructor field. -/
def boundParams (f : Name) : MetaM (Array Bool) := boundParamsAt 2 f

/-- Whether `e`, applied to fresh binders for its arguments, reduces to
`False`. -/
def holdsOfNothing (e : Expr) : MetaM Bool := do
  forallTelescope (← inferType e) fun ys _ => do
    return (← whnf (mkAppN e ys)).isConstOf ``False

/-- Whether the type `t` has no value: an inductive type with no
constructor. -/
def noValue (t : Expr) : MetaM Bool := do
  match (← whnf t).getAppFn with
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.inductInfo i) => return i.ctors.isEmpty
    | _ => return false
  | _ => return false

/-- Whether `a` is a trait-impl dictionary: its type is an application of a
trait (`traitStructure`), and it is closed (no free variable) and built from
impl constants: a definition Aeneas wrote (not a constructor, a projection
or an auxiliary definition), applied only to types, instances, proofs and
other such dictionaries. Rust's monomorphisation fixes it, as it fixes a
type argument, so it is not a value of the configuration. A structure
written in place (`{ reserved := … }`), and a number or any other value
given to an impl constant (a const generic's size), are not. -/
partial def dictionary (ctx : RfcAcceptance.Context) (a : Expr) : MetaM Bool := do
  if a.hasFVar || a.hasMVar then return false
  let .const trait _ := (← whnfR (← inferType a)).getAppFn | return false
  unless ← traitStructure ctx trait do return false
  let .const c _ := a.getAppFn | return false
  let env ← getEnv
  unless env.find? c matches some (.defnInfo _) do return false
  if env.isProjectionFn c || auxiliary env c then return false
  unless ← byAeneas ctx c do return false
  for x in a.getAppArgs do
    unless (← notValue x) || (← dictionary ctx x) do return false
  return true

/-- The constructor answer `new a₁ … aₙ = ok (some s₀)` or `= ok s₀`, when
`t` is one: the constructor, its arguments that are values, and the start
state. An argument that is not a binder fixes the configuration (B3). -/
def constructorAnswer (ctx : RfcAcceptance.Context) (xs : Array Expr) (t : Expr) :
    MetaM (Option (Name × Array Expr × Expr)) := do
  let some (_, lhs, rhs) := t.eq? | return none
  let start (r : Expr) : Option Expr :=
    match r.getAppFnArgs with
    | (`Aeneas.Std.Result.ok, #[_, v]) =>
      match v.getAppFnArgs with
      | (``Option.some, #[_, s]) => if s.isFVar && xs.contains s then some s else none
      | _ => if v.isFVar && xs.contains v then some v else none
    | _ => none
  let call (l : Expr) : MetaM (Option (Name × Array Expr)) := do
    let .const c _ := l.getAppFn | return none
    -- A function the translation defines: not a field of a translated
    -- trait or structure (`rows.count`), not an auxiliary definition.
    let env ← getEnv
    unless env.find? c matches some (.defnInfo _) do return none
    if env.isProjectionFn c || auxiliary env c then return none
    unless ← translated ctx c do return none
    let mut config := #[]
    for a in l.getAppArgs do
      unless ← notValue a do config := config.push a
    return some (c, config)
  for (l, r) in [(lhs, rhs), (rhs, lhs)] do
    if let some s := start r then
      if let some (c, config) ← call l then
        unless config.any (·.containsFVar s.fvarId!) do return some (c, config, s)
  return none

/-- A state-transform argument is supplied by the theorem, a translated
dictionary, or a constructor packing supplied values. -/
partial def suppliedArgument (ctx : RfcAcceptance.Context) (xs : Array Expr)
    (a : Expr) : MetaM Bool := do
  if xs.contains a then return true
  if ← dictionary ctx a then return true
  let .const c _ := a.getAppFn | return false
  unless (← getEnv).find? c matches some (.ctorInfo _) do return false
  let mut supplied := false
  for arg in a.getAppArgs do
    if ← notValue arg then continue
    unless ← suppliedArgument ctx xs arg do return false
    supplied := true
  return supplied

/-- A translated call from the previous state, returning a distinct state
of the same type. It belongs to the constructor's translation. -/
def stateCall (ctx : RfcAcceptance.Context) (xs : Array Expr)
    (constructor : Name) (previous t : Expr) : MetaM (Option Expr) := do
  let some (call, args, next) ← constructorAnswer ctx xs t | return none
  unless (← constSource ctx call) == (← constSource ctx constructor) do return none
  unless args.contains previous && next != previous do return none
  unless ← isDefEq (← inferType previous) (← inferType next) do return none
  for a in args do
    unless ← suppliedArgument ctx xs a do return none
  return some next

/-- A state-building hypothesis may be a translated call, or an optional
call with identity in the absent branch and the same result in the present
branch. An equality alone is not a state-building hypothesis. -/
def stateStep (ctx : RfcAcceptance.Context) (xs : Array Expr)
    (constructor : Name) (previous t : Expr) : MetaM (Option Expr) := do
  if let some next ← stateCall ctx xs constructor previous t then return some next
  let (``Option.casesOn, #[_, _, choice, absent, present]) := t.getAppFnArgs | return none
  unless xs.contains choice do return none
  let some (_, l, r) := absent.eq? | return none
  let next := if l == previous then r else if r == previous then l else previous
  unless xs.contains next && next != previous do return none
  let .lam n ty body bi := present | return none
  withLocalDecl n bi ty fun value => do
    let result ← stateCall ctx (xs.push value) constructor previous (body.instantiate1 value)
    return if result == some next then some next else none

/-- The hypotheses and states on a constructor path. -/
structure StartPath where
  used : Array Expr := #[]
  states : Array Expr := #[]

/-- Find paths from a constructor answer to the related state. Each step
consumes a distinct hypothesis and never revisits a state. Two paths are
enough to detect ambiguity. -/
def startPaths (ctx : RfcAcceptance.Context) (xs hyps : Array Expr)
    (constructor : Name) (current target : Expr) (path : StartPath) :
    Nat → MetaM (Array StartPath)
  | 0 => pure (if current == target then #[path] else #[])
  | fuel + 1 => do
    if current == target then return #[path]
    let mut paths := #[]
    for h in hyps do
      if path.used.contains h then continue
      let some next ← stateStep ctx xs constructor current (← inferType h) | continue
      if path.states.contains next then continue
      let more ← startPaths ctx xs hyps constructor next target
        { used := path.used.push h, states := path.states.push next } fuel
      paths := paths ++ more
      if paths.size > 1 then return paths
    return paths

/-- The antecedents of the implications of `e`, in positive position, as
text (printed where their binders are in scope), leaving out those that
apply a binder (a relation's `Rel s l h`). -/
partial def antecedents (e : Expr) (acc : Array String) : MetaM (Array String) := do
  match e with
  | .forallE n t b bi =>
    -- The relation's own antecedent (`Rel s l h`, its head a binder) is not
    -- a condition of the clause's own.
    let own := !b.hasLooseBVars && (← isProp t) && !t.getAppFn.isFVar
    let acc ← if own then pure (acc.push (← short t 150)) else pure acc
    withLocalDecl n bi t fun x => antecedents (b.instantiate1 x) acc
  | _ =>
    match e.getAppFnArgs with
    | (``And, #[a, b]) => antecedents b (← antecedents a acc)
    | (``Or, #[a, b]) => antecedents b (← antecedents a acc)
    | (``Exists, #[_, .lam n t b bi]) =>
      withLocalDecl n bi t fun x => antecedents (b.instantiate1 x) acc
    | _ => return acc

/-- Whether `a` is one of the binders `xs`, or a field of one (`mem.rows.count`). -/
partial def ownField (xs : Array Expr) (a : Expr) : MetaM Bool := do
  if xs.contains a then return true
  let .const c _ := a.getAppFn | return false
  let some field ← getProjectionFnInfo? c | return false
  if a.getAppNumArgs == field.numParams + 1 then ownField xs a.appArg! else return false

/-- Whether the arguments of the storage form `t` are the storage's own, and for `GrowsLawful` the `growingFields` of one memory. -/
def ownStorage (xs : Array Expr) (t : Expr) : MetaM Bool := do
  let values ← t.getAppArgs.filterM fun a => return !(← notValue a)
  unless ← values.allM (ownField xs) do return false
  return !t.isAppOf `Machines.Storage.GrowsLawful ||
    (values.map (·.getAppFn.constName) == growingFields && values.all (·.appArg! == values[0]!.appArg!))

/-- The names of the binders among `xs` that `e` names. -/
def namesIn (xs : Array Expr) (e : Expr) : MetaM (List String) := do
  let mut out := []
  for x in xs do
    if e.containsFVar x.fvarId! && !(← isTypeFamily (← inferType x)) then
      out := out ++ [toString (← x.fvarId!.getUserName).eraseMacroScopes]
  return out

/-- What the checks found: the refusals, and what the report names. -/
structure Found where
  refusals : Array String := #[]
  report : Array String := #[]
  constructor : Option Name := none

/-- Adds a refusal. -/
def Found.refuse (f : Found) (why : String) : Found := { f with refusals := f.refusals.push why }

/-- Adds a report line. -/
def Found.note (f : Found) (line : String) : Found := { f with report := f.report.push line }

/-- Check B3 on `e`, which `what` names: its literals, at most four listed. -/
def checkLiterals (found : Found) (what : String) (e : Expr) : MetaM Found := do
  let (_, lits) ← (literals e).run #[]
  let mut found := found
  for l in lits.toList.take 4 do
    found := found.refuse
      s!"B3 (every configuration): {what} fixes the value {l}; a literal stands only as a bound"
  if lits.size > 4 then
    found := found.refuse s!"B3 (every configuration): and {lits.size - 4} more literals in {what}"
  return found

/-- Checks C1 to C4, and B3, on the argument `a` of the form, the parameter
`nm`; `s` is the start state; `bound` when the form uses the parameter only
as a bound. The layer, when `a` is one. -/
def checkArgument (ctx : RfcAcceptance.Context) (found : Found) (nm : Name) (a s : Expr) (bound : Bool) :
    MetaM (Found × Option Expr) := do
  let mut found := found
  -- B3 skips a bound, and an argument C1 or C3 already refused.
  let mut skip := bound
  let mut machine := none
  if ← notValue a then return (found, none)
  if a.containsFVar s.fvarId! then
    found := found.refuse
      s!"C1 (form): the form's argument {nm} names the start state {← s.fvarId!.getUserName}: {← short a}"
    skip := true
  -- What B3 reads of the argument: an API's call (its `admits` is C2's).
  let mut value := a
  let ty ← whnfR (← inferType a)
  match ty.getAppFn.constName? with
  | some `fictionet_core.layer.Takes =>
    machine := some a
    let ok ← match a.getAppFn with
      | .const c _ => translated ctx c
      | _ => pure false
    unless ok do
      found := found.refuse
        s!"C1 (form): the form's layer {nm} is not an instance of an Aeneas translation: {← short a}"
      skip := true
  | some `Machines.Calls.Api =>
    let admits ← whnf (← mkAppM `Machines.Calls.Api.admits #[a])
    let all ← lambdaTelescope admits fun _ b => do return (← whnf b).isConstOf ``True
    unless all do
      found := found.refuse s!"C2 (API): the API admits only some calls: {← short admits 300}"
    let call ← whnf (← mkAppM `Machines.Calls.Api.call #[a])
    value := call
    let runs ← lambdaTelescope call fun _ b => b.getUsedConstants.anyM (translated ctx)
    unless runs do
      found := found.refuse
        s!"C1 (form): the API's call runs no function of an Aeneas translation: {← short call}"
    if ← noValue (ty.getArg! 1) then
      found := found.refuse
        s!"C4 (nothing ruled out): the API's calls are of type {← short (ty.getArg! 1)}, which has no value: the theorem covers no call"
  | some `Machines.Reading =>
    -- A constant of an RFC spec or of core/verification, applied to types
    -- and binders only: not a structure written in place, and not a
    -- combinator given conversions written in place.
    let mut ok ← match a.getAppFn with
      | .const c _ => do
        let src ← constSource ctx c
        let ctor := (← getEnv).find? c matches some (.ctorInfo _)
        pure (!ctor && (src matches .rfc _ || src == .framework))
      | _ => pure false
    for x in a.getAppArgs do
      unless (← notValue x) || x.isFVar do ok := false
    unless ok do
      found := found.refuse
        s!"C3 (reading): the reading {nm} is not a constant of an RFC spec or of core/verification applied to binders: it is written at the theorem: {← short a}"
      skip := true
    for field in [`Machines.Reading.up, `Machines.Reading.down] do
      if ← holdsOfNothing (← mkAppM field #[a]) then
        found := found.refuse
          s!"C4 (nothing ruled out): the reading's {field.getString!} is False: nothing it reads is checked"
  | _ =>
    if ← forallTelescope ty fun _ b => return b.isProp then
      if ← holdsOfNothing a then
        found := found.refuse s!"C4 (nothing ruled out): the form's relation {nm} holds of nothing: {← short a}"
  unless skip do
    found ← checkLiterals found s!"the form's argument {nm}" value
  return (found, machine)

/-- A clause beside the form, when `e` is `C m s₀ Rel ∧ F …` with `C` one of `clauseForms`: the clause, and `F …`. -/
def clauseBeside (ctx : RfcAcceptance.Context) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (``And, #[clause, form]) := e.getAppFnArgs | return none
  let .const c _ := clause.getAppFn | return none
  unless clauseForms.contains c && (← framework ctx c) do return none
  return some (clause, form)

/-- Checks C1 to C4 on the conclusion `body`: `∃ Rel, Rel s₀ [] [] ∧ F …`, or with a clause before `F`.
The form's layers (one for a layer's form, four for the stack's). -/
def checkForm (ctx : RfcAcceptance.Context) (found : Found) (start : Option Expr) (body : Expr) :
    MetaM (Found × Array Expr) := do
  let handWritten : MetaM (Found × Array Expr) := do
    let ants ← antecedents body #[]
    let lines := (ants.toList.take 3).map fun a => s!"\n   antecedent: {a}"
    return (found.refuse
      (s!"C1 (form): the conclusion is not `∃ Rel, Rel s₀ [] [] ∧ F …` with F one of {forms.toList}: it is written by hand, with {ants.size} antecedent{if ants.size == 1 then "" else "s"} of its own" ++
        String.join lines), #[])
  let (``Exists, #[_, .lam n t b bi]) := body.getAppFnArgs | handWritten
  withLocalDecl n bi t fun r => do
    let (``And, #[first, rest]) := (b.instantiate1 r).getAppFnArgs | handWritten
    let beside ← clauseBeside ctx rest
    let form := (beside.map (·.2)).getD rest
    let .const f ls := form.getAppFn | handWritten
    unless forms.contains f && (← framework ctx f) do return ← handWritten
    let startOk := first.getAppFn == r && first.getAppNumArgs == 3 &&
      (first.getArg! 1).isAppOfArity ``List.nil 1 && (first.getArg! 2).isAppOfArity ``List.nil 1 &&
      (match start with
        | some s => first.getArg! 0 == s
        | none => (first.getArg! 0).isFVar)
    unless startOk do
      return (found.refuse
        s!"C1 (form): the first conjunct is not `Rel s₀ [] []` for the start state: {← short first}", #[])
    let s := first.getArg! 0
    let names ← forallTelescope (← inferType (mkConst f ls)) fun ps _ =>
      ps.mapM fun p => p.fvarId!.getUserName
    let bounds ← boundParams f
    let args := form.getAppArgs
    let mut found := found.note s!"form: {f}"
    let mut machines := #[]
    let mut related := false
    for i in [0:args.size] do
      let a := args[i]!
      if a == r then
        related := true
        continue
      let (found', m) ← checkArgument ctx found (names.getD i `arg) a s (bounds.getD i false)
      found := found'
      if let some m := m then machines := machines.push m
    unless related do
      found := found.refuse "C1 (form): the form's relation is not the existential `Rel`"
    if let some (clause, _) := beside then
      let values ← clause.getAppArgs.filterM fun a => return !(← notValue a)
      let fits := match values with
        | #[m, s', r'] => m.isFVar && machines.any (·.containsFVar m.fvarId!) && s' == s && r' == r
        | _ => false
      if fits then
        found := found.note s!"clause: {clause.getAppFn.constName!}"
      else
        found := found.refuse
          s!"C1 (form): the clause beside the form is not on storage a layer takes, the start state and the form's relation: {← short clause}"
    return (found, machines)

/-- The binder `s` of a conclusion `∃ Rel, Rel s [] [] ∧ …`. -/
def startOf (xs : Array Expr) (body : Expr) : MetaM (Option Expr) := do
  let (``Exists, #[_, .lam n t b bi]) := body.getAppFnArgs | return none
  withLocalDecl n bi t fun r => do
    let (``And, #[first, _]) := (b.instantiate1 r).getAppFnArgs | return none
    if first.getAppFn == r && first.getAppNumArgs == 3 then
      let s := first.getArg! 0
      if s.isFVar && xs.contains s then return some s
    return none

/-- Checks B1, B3 (on the hypotheses) and C1 to C4 on a statement. -/
def checkStatement (ctx : RfcAcceptance.Context) (type : Expr) : MetaM Found := do
  let type ← unfoldLocal ctx type
  forallTelescope type fun xs body => do
    let mut found : Found := {}
    let mut hyps : Array Expr := #[]
    for x in xs do
      let t ← inferType x
      if ← isTypeLike t then continue
      if (← isProp t) || (← carriesProof ctx t) then hyps := hyps.push x
    -- B1: the constructor answer, for the start state the conclusion
    -- relates to the empty log when it does.
    let related ← startOf xs body
    let mut answer : Option (Expr × Name × Array Expr × Expr) := none
    let mut acceptedPath : StartPath := {}
    let mut candidates : Array (Expr × Name × Array Expr × Expr) := #[]
    for h in hyps do
      if let some a ← constructorAnswer ctx xs (← inferType h) then
        candidates := candidates.push (h, a)
    let mut answers := 0
    for candidate in candidates do
      let (h, c, _, s) := candidate
      -- A call from a state built by another candidate is a step, not a
      -- second constructor. Do not let it bypass that earlier answer.
      let mut derived := false
      for other in candidates do
        if other.1 == h then continue
        let next ← stateCall ctx xs other.2.1 other.2.2.2 (← inferType h)
        if next == some s then derived := true
      if derived then continue
      let path : StartPath := { used := #[h], states := #[s] }
      let paths ← startPaths ctx xs hyps c s (related.getD s) path hyps.size
      answers := answers + paths.size
      if answer.isNone then
        if let some path := paths[0]? then
          answer := some candidate
          acceptedPath := path
    if answers > 1 then
      found := found.refuse
        s!"B1 (hypotheses): {answers} hypotheses are constructor answers; the start state is built by one"
    let start := acceptedPath.states.back?
    match answer with
    | none =>
      found := found.refuse
        "B1 (hypotheses): no hypothesis is the constructor's answer `new cfg = ok (some s₀)` of a function of an Aeneas translation on binders, so the start state is assumed, not built"
    | some (h, c, config, s) =>
      found := { found with constructor := some c }
      found := found.note
        s!"constructor: {← h.fvarId!.getUserName}, {c} on {← namesIn xs (mkAppN (mkConst c) config)} builds {← s.fvarId!.getUserName}"
      for step in acceptedPath.used.toList.drop 1 do
        found := found.note s!"initialization: {← step.fvarId!.getUserName}"
      for a in config do
        -- A trait-impl dictionary is fixed by monomorphisation, not by the
        -- configuration.
        unless (a.isFVar && xs.contains a) || (← dictionary ctx a) do
          found := found.refuse
            s!"B3 (every configuration): the constructor's argument {← short a 80} is not a binder, so it fixes the configuration; the theorem is for every configuration the constructor accepts"
    -- C1 to C4.
    let (found', machines) ← checkForm ctx found start body
    found := found'
    -- B1: every other hypothesis.
    let users := (match answer with | some (_, _, config, _) => config.toList | none => []) ++
      machines.toList
    for h in hyps do
      if acceptedPath.used.contains h then continue
      let t ← inferType h
      let name := (← h.fvarId!.getUserName).eraseMacroScopes
      let head := t.getAppFn.constName?
      let isForm (list : Array Name) : MetaM Bool := do
        match head with
        | some c => return list.contains c && (← framework ctx c)
        | none => return false
      if ← isForm storageForms then
        let mut others := #[]
        for x in xs do
          if !t.containsFVar x.fvarId! || (← isTypeLike (← inferType x)) then continue
          if acceptedPath.states.contains x || !users.any (·.containsFVar x.fvarId!) then
            others := others.push x
        if !(← ownStorage xs t) then
          found := found.refuse
            s!"B1 (hypotheses): {name} is a storage form, and not on the fields of a storage that it is for: {← short t}"
        else if others.isEmpty then
          found := found.note s!"storage: {name}, {head.get!}"
          found ← checkLiterals found s!"hypothesis {name}" t
        else
          found := found.refuse
            s!"B1 (hypotheses): {name} is a storage form on {← namesIn others t}, which is not storage the constructor or the layer takes: {← short t}"
      else if ← isForm livenessForms then
        if acceptedPath.states.any (t.containsFVar ·.fvarId!) then
          found := found.refuse s!"B1 (hypotheses): {name} is a liveness form on the start state: {← short t}"
        else
          found := found.note s!"liveness: {name}, {head.get!}"
          found ← checkLiterals found s!"hypothesis {name}" t
      else if !(← isProp t) then
        found := found.refuse
          s!"B1 (hypotheses): {name} is a binder whose type carries a proof, a hypothesis in its type, and is not a storage form {storageForms.toList}: {← short t}"
      else
        found := found.refuse
          s!"B1 (hypotheses): {name} names {← namesIn xs t} and is not a constructor answer, a storage form {storageForms.toList} or a liveness form {livenessForms.toList}: {← short t}"
    return found

/-- Whether `type` is `∃ s, new c = ok (some s)` with `c` closed. -/
def startsShape (new : Name) (type : Expr) : MetaM Bool := do
  let (``Exists, #[_, .lam n t b bi]) := type.getAppFnArgs | return false
  withLocalDecl n bi t fun s => do
    let some (_, l, r) := (b.instantiate1 s).eq? | return false
    let rightStart := match r.getAppFnArgs with
      | (`Aeneas.Std.Result.ok, #[_, v]) => v.isAppOfArity ``Option.some 2 && v.appArg! == s
      | _ => false
    return rightStart && l.isAppOf new && !l.hasFVar

/-- Check B2 on one theorem: `∃ s, new c = ok (some s)` for the constructor
`new` on a closed configuration, proved on the foundations. -/
def checkStart (ctx : RfcAcceptance.Context) (new : Option Name) (thm : Name) :
    MetaM (Option String) := do
  let type ← unfoldLocal ctx (← statementOf thm)
  let some new := new
    | return some s!"B2 (a configuration the constructor accepts): {thm} cannot be checked: the statement has no constructor answer"
  unless ← startsShape new type do
    return some s!"B2 (a configuration the constructor accepts): {thm} does not state `∃ s, {new} c = ok (some s)` with a configuration c that has no free variable: {← short type}"
  let extra ← extraAxioms thm
  unless extra.isEmpty do
    return some s!"B2 (a configuration the constructor accepts): {thm} rests on {extra.toList}"
  return none

syntax (name := stackShape) "#stack_shape " ident
  (ppIndent(ppLine "(" &"starts" " := " ident+ ")"))? : command

@[command_elab stackShape] def elabStackShape : CommandElab := fun stx => do
  let `(#stack_shape $thmId $[(starts := $starts*)]?) := stx | throwUnsupportedSyntax
  let ctx ← context
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo thmId
  let type ← liftCoreM <| statementOf thm
  let found ← liftTermElabM <| checkStatement ctx type
  let mut refusals := found.refusals
  let mut report := found.report
  let starts := starts.getD #[]
  if starts.isEmpty then
    refusals := refusals.push
      "B2 (a configuration the constructor accepts): no theorem is named in `(starts := …)` that the constructor accepts the default configuration"
  for s in starts do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s
    match ← liftTermElabM <| checkStart ctx found.constructor name with
    | some why => refusals := refusals.push why
    | none => report := report.push s!"starts: {name}"
  unless refusals.isEmpty do
    -- In the order of the checks, each check's lines in the order found.
    let order := ["B1", "B2", "B3", "C1", "C2", "C3", "C4"]
    let sorted := order.flatMap fun k => refusals.toList.filter (·.startsWith k)
    throwError "#stack_shape {thm} refused:\n{"\n".intercalate sorted}"
  logInfo m!"#stack_shape {thm}: accepted\n{"\n".intercalate report.toList}"

end StackShape
