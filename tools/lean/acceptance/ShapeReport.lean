import Lean
import RfcTags
import RfcAcceptanceCore
import StackShape

/-! # The shape report: `#stack_shape_report`

`#stack_shape` checks the form of a top theorem. The classes of holes found
in the readings of link, IP, UDP and TCP sit inside the readings it
accepts: the `Rfc` a top theorem names. `#stack_shape_report t` reads them.
It is report only: it prints its findings as information and fails no
build. When the plan's step 4 lands, its checks move into `#stack_shape`'s
refusals. `t` is a top theorem (each `Rfc` its form takes is read) or a
definition whose value is an `Rfc` (read for any arguments).

The reading is the `Rfc` with its wrappers unfolded (`tcpHostForm` is
`HostCalls.form` with its configuration); its events are the constructors
of its event type. Each constructor is followed down every way its four
sides (`below`, `above`, `up`, `down`) can come out: where a side is stuck
on an argument (a `match` on an `Option`, the list of frames), the argument
is split into its constructors, at most six deep. A path is one such
event: a constructor with the constructors chosen for its arguments.

* **C5, tagged discards.** A path that takes an input (`below` or `above`
  not empty) and gives nothing (`up` and `down` empty) is a discard. Each
  one must be named, by constructor, by an `@[rfc_discard P C …]` tag (see
  `RfcTags`): the predicate `P` quotes the RFC's permission in its
  docstring (`RFC text (verbatim):`), the step at that constructor reaches
  `P`, and the tagged theorem is a negative witness about `P` or the
  constructor resting on the foundations alone. Untagged discards are
  listed, with whether the step leaves the state unchanged (a drop) or
  keeps the input in the state.
* **C6, a nonvacuous `Due`.** The reading's `Due` must not be the default
  `False`, unless it is a definition tagged `@[rfc_no_deadline]` whose
  docstring quotes the RFC. A theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l
  t` for the same reading must exist (the witness that recoverability can
  fail), and the theorems stating `r.Recoverable l t` at every `t` (no
  hypothesis names `t`) are listed: each one says the reading has no
  deadline.
* **C7, logs finished only by timer or drain events.** A path that takes
  nothing from either neighbour is an `Own` event, the kind
  `Rfc.Recoverable` may finish a log with. Each must be tagged
  `@[rfc_trigger timer C …]` or `@[rfc_trigger drain C …]` on a negative
  witness naming the constructor. The theorems concluding `r.Recoverable`
  for the reading whose proofs name the constructor are listed with it: an
  untagged event they name is an event used to finish logs with no trigger.
  An event argument of function type, or a structure of functions, is a
  free choice of the log and is listed too.
* **B3, the readings' configuration.** The values the reading is applied
  to are followed into the structures they build (unfolding the
  definitions of the specs, of `core/verification` and of the theorem's own
  package that build them, which `#stack_shape`'s B3 does not enter), and
  every field fixed to a closed value (a literal, a Rust constant, a
  function written in place) is listed, with the field's tag; so are the
  literals inside a function written in place for a field built from
  binders (`getMaxSizes := fun … => (lengthLimit true 0, …)`). Each
  `Reading` the form takes is read the same way: every structure written in
  its definition, or in the `rfc-form` definitions it names, with a field
  given a closed value (TCP's `returnRoute := none`, IP's link failure read
  as a constant record).
* **E, configuration fields.** Every field of those structures carries one
  of `@[rfc_must v]` (only the value `v`), `@[rfc_from_config]` (a binder,
  never a literal) or `@[rfc_optional S.f …]` (on the theorem that the Rust
  implements the branch chosen, the field's docstring quoting the RFC). A
  fixed value in an `rfc_from_config` field, or one other than `v` in an
  `rfc_must` field, is listed as a violation; untagged fields are listed.
-/

open Lean Elab Command Meta

namespace ShapeReport

open RfcAcceptance StackShape RfcTags

/-- Runs `x` with a heartbeat budget of its own (the limit itself is not
raised); a timeout or an error gives `none`, so the report never fails a
build. -/
def guarded (x : MetaM α) : MetaM (Option α) :=
  withCurrHeartbeats do
    tryCatchRuntimeEx (some <$> x) fun _ => pure none

/-- What one side of an event gives, as far as its constructors show. -/
inductive Side where
  | empty
  | some
  | unknown
  deriving BEq, Inhabited

/-- The side `e` (a list) as its head shows it. -/
def sideOf (e : Expr) : MetaM Side := do
  let w ← whnf e
  if w.isAppOf ``List.nil then return .empty
  if w.isAppOf ``List.cons then return .some
  return .unknown

/-- Whether nothing blocks `w`: a constructor, a literal, a binder. -/
def settled (w : Expr) : MetaM Bool := do
  if w.isLit || w.isLambda || w.isForall || w.isSort then return true
  isConstructorApp w

/-- The variable among `cands` whose value `t` waits on: the discriminant
of a stuck `match`, the major premise of a stuck recursor, or one found in
the arguments of a stuck application. -/
partial def blocker (cands : Array Expr) (fuel : Nat) (t : Expr) : MetaM (Option Expr) := do
  if fuel == 0 then return none
  let w ← whnf t
  if w.isFVar then return if cands.contains w then some w else none
  if ← settled w then return none
  if let .proj _ _ b := w then return ← blocker cands (fuel - 1) b
  if let some app ← matchMatcherApp? w (alsoCasesOn := true) then
    for d in app.discrs do
      if let some x ← blocker cands (fuel - 1) d then return some x
    -- A nested pattern (`.send4 … (.refused why)`) waits inside the
    -- matcher's body, on an argument of a discriminant: unfold the matcher.
    let .const m ls := w.getAppFn | return none
    let some (.defnInfo d) := (← getEnv).find? m | return none
    return ← blocker cands (fuel - 1) ((d.value.instantiateLevelParams d.levelParams ls).beta w.getAppArgs)
  if let .const c _ := w.getAppFn then
    if let some (.recInfo rv) := (← getEnv).find? c then
      match w.getAppArgs[rv.getMajorIdx]? with
      | some m => return ← blocker cands (fuel - 1) m
      | none => return none
  for a in w.getAppArgs.reverse do
    if ← notValue a then continue
    if let some x ← blocker cands (fuel - 1) a then return some x
  return none

/-- The constructors a variable can be split into: those of an inductive
type with no indices that is not a proposition, with its parameters and
universe levels. -/
def splittable (x : Expr) : MetaM (Option (Array Name × Array Expr × List Level)) := do
  let t ← whnf (← inferType x)
  if ← isProp t then return none
  let .const i us := t.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? i | return none
  if iv.numIndices != 0 then return none
  return some (iv.ctors.toArray, t.getAppArgs.extract 0 iv.numParams, us)

/-- The short name of a constant: its last component. -/
def shortName (n : Name) : String := (n.updatePrefix .anonymous).toString

/-- One event as far as the report reads it. -/
structure Path where
  /-- The constructors chosen, the event's own first. -/
  ctors : Array Name := #[]
  /-- The arguments split, as `x := c`. -/
  splits : Array String := #[]
  below : Side := .unknown
  above : Side := .unknown
  up : Side := .unknown
  down : Side := .unknown
  /-- What the report says of it (filled in by the checks). -/
  notes : Array String := #[]
  /-- The step leaves the state as it was (`q' = q`); none when the reading
  has no step relation to read. -/
  unchanged : Option Bool := none
  /-- The step at this event reduces to `False`: no log has it. -/
  ruledOut : Bool := false
  deriving Inhabited

/-- The path as text: `recv4 [out := none]`. -/
def Path.show (p : Path) : String :=
  let top := shortName (p.ctors[0]?.getD .anonymous)
  if p.splits.isEmpty then top else s!"{top} [{", ".intercalate p.splits.toList}]"

/-- Takes an input from a neighbour and gives nothing to either. -/
def Path.silent (p : Path) : Bool :=
  (p.below != .empty || p.above != .empty) && p.up == .empty && p.down == .empty &&
    (p.below == .some || p.above == .some)

/-- Takes nothing from either neighbour (`Rfc.Own`). -/
def Path.own (p : Path) : Bool := p.below == .empty && p.above == .empty

/-- Every path of the event `ev` (whose argument variables are `cands`),
`depth` splits deep at most; `k` reads each path inside its binders, with
the variables of its arguments. -/
partial def explore (r : Expr) (cands : Array Expr) (ev : Expr) (p : Path) (depth : Nat)
    (k : Path → Expr → Array Expr → MetaM Path) : MetaM (Array Path) := do
  let fields := #[`Machines.Rfc.below, `Machines.Rfc.above, `Machines.Rfc.up, `Machines.Rfc.down]
  let mut sides : Array (Expr × Side) := #[]
  for f in fields do
    let e ← mkAppM f #[r, ev]
    sides := sides.push (e, ← sideOf e)
  let p := { p with below := sides[0]!.2, above := sides[1]!.2, up := sides[2]!.2, down := sides[3]!.2 }
  if depth == 0 || sides.all (·.2 != .unknown) then return #[← k p ev cands]
  let mut found := none
  for (e, s) in sides do
    if s == .unknown then
      if let some x ← blocker cands 12 e then
        found := some x
        break
  let some x := found | return #[← k p ev cands]
  let some (ks, params, us) ← splittable x | return #[← k p ev cands]
  let name := (← x.fvarId!.getUserName).eraseMacroScopes
  let mut out := #[]
  for kn in ks do
    let kApp := mkAppN (mkConst kn us) params
    let sub ← forallTelescopeReducing (← inferType kApp) fun ys _ => do
      let ev' := ev.replaceFVar x (mkAppN kApp ys)
      let ys' ← ys.filterM fun y => return !(← notValue y)
      explore r ((cands.erase x) ++ ys') ev'
        { p with splits := p.splits.push s!"{name} := {shortName kn}", ctors := p.ctors.push kn }
        (depth - 1) k
    out := out ++ sub
  return out

/-- Whether `t`, the type of an event's argument, is a function or a
structure with a function among its fields: a free choice of the log. -/
def functionTyped (t : Expr) : MetaM Bool := do
  let t ← whnf t
  if t.isForall then return !(← isProp t)
  let .const c _ := t.getAppFn | return false
  let env ← getEnv
  unless isStructure env c do return false
  let some (.inductInfo i) := env.find? c | return false
  let [k] := i.ctors | return false
  let some info := env.find? k | return false
  forallTelescopeReducing (info.instantiateTypeLevelParams (t.getAppFn.constLevels!)) fun ys _ => do
    (ys.extract i.numParams ys.size).anyM fun y => do
      let yt ← whnf (← inferType y)
      return yt.isForall && !(← isProp yt)

/-- The constants `start` reaches through the definitions of the specs, of
`core/verification` and of any hand-written package, at most `limit` of them,
stopping at the translation, Aeneas's library and Lean's core. -/
partial def reaches (ctx : RfcAcceptance.Context) (start : Array Name) (target : Name) (limit : Nat := 4000) :
    CoreM Bool := do
  let mut todo := start.toList
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if c == target then return true
    if seen.contains c || seen.size ≥ limit then continue
    seen := seen.insert c
    match ← constSource ctx c with
    | .leanCore | .library | .translation .. => continue
    | _ =>
      match (← getEnv).find? c with
      | some (.defnInfo d) => todo := d.value.getUsedConstants.toList ++ todo
      | _ => pure ()
  return false

/-- The docstring of `c` holds a quote `cargo xtask rfc-quotes` checks. -/
def quoted (c : Name) : CoreM Bool := do
  match ← findDocString? (← getEnv) c with
  | some s => return (s.splitOn "RFC text (verbatim):").length > 1
  | none => return false

/-- Why the witness `w` is not a negative witness about one of `about`, or
none: a theorem whose conclusion is a negation, naming one of `about`,
resting on the foundations alone. -/
def badWitness (w : Name) (about : Array Name) : MetaM (Option String) := do
  let some (.thmInfo ti) := (← getEnv).find? w | return some s!"{w} is not a theorem"
  let negation ← forallTelescope ti.type fun _ b => return b.isAppOf ``Not || b.isConstOf ``False
  unless negation do return some s!"{w} does not conclude a negation"
  let used := ti.type.getUsedConstants
  unless about.any used.contains do
    return some s!"{w} names none of {about.toList}"
  let extra ← extraAxioms w
  unless extra.isEmpty do return some s!"{w} rests on {extra.toList}"
  return none

/-- The step relation of a reading built by `Rfc.ofSteps`: the `step` its
`Allowed` runs (`∃ q, Rfc.Runs init step log q`). -/
def stepOf (r : Expr) : MetaM (Option Expr) := do
  let allowed ← whnf (← mkAppM `Machines.Rfc.Allowed #[r])
  let found := allowed.find? fun e => e.isAppOf `Machines.Rfc.Runs && e.getAppNumArgs == 6
  match found with
  | some e =>
    let step := e.getArg! 3
    return if step.hasLooseBVars then none else some step
  | none => return none

/-- The body of the step at the event `ev`, with fresh states. -/
def stepAt (step ev : Expr) (k : Expr → Expr → Expr → MetaM α) : MetaM (Option α) := do
  let ty ← whnf (← inferType step)
  let .forallE n q _ _ := ty | return none
  withLocalDeclD n q fun s => withLocalDeclD `q' q fun s' => do
    let body ← whnf (mkApp3 step s ev s')
    return some (← k body s s')

/-- Whether the proposition `e` reduces to `False` through its
conjunctions, existentials and disjunctions (each disjunct): a step no log
has, such as UDP's `.step (.arrival …) (.send …)`. -/
partial def refuted (fuel : Nat) (e : Expr) : MetaM Bool := do
  if fuel == 0 then return false
  let w ← whnf e
  if w.isConstOf ``False then return true
  -- `x ≠ x` (`SendResultUp6`'s `frames ≠ []` at `frames := []`).
  if let .forallE _ d b _ := w then
    if b.isConstOf ``False then
      if let some (_, x, y) := d.eq? then
        if ← withReducible (isDefEq x y) then return true
  match w.getAppFnArgs with
  | (``And, #[a, b]) => return (← refuted (fuel - 1) a) || (← refuted (fuel - 1) b)
  | (``Or, #[a, b]) => return (← refuted (fuel - 1) a) && (← refuted (fuel - 1) b)
  -- Two different constructors are never equal (`.sent = .refused why`).
  | (``Eq, #[_, x, y]) =>
    let x ← whnf x
    let y ← whnf y
    match x.getAppFn, y.getAppFn with
    | .const cx _, .const cy _ =>
      let env ← getEnv
      return cx != cy && (env.find? cx matches some (.ctorInfo _)) &&
        (env.find? cy matches some (.ctorInfo _))
    | _, _ => return false
  | (``Exists, #[_, .lam n t b bi]) =>
    withLocalDecl n bi t fun x => refuted (fuel - 1) (b.instantiate1 x)
  | _ => return false

/-- Whether some conjunct of the proposition `e`, reduced through its
conjunctions and existentials, meets `f`. -/
partial def anyConjunct (fuel : Nat) (e : Expr) (f : Expr → Bool) : MetaM Bool := do
  if fuel == 0 then return false
  let w ← whnf e
  if f w then return true
  match w.getAppFnArgs with
  | (``And, #[a, b]) => return (← anyConjunct (fuel - 1) a f) || (← anyConjunct (fuel - 1) b f)
  | (``Exists, #[_, .lam n t b bi]) =>
    withLocalDecl n bi t fun x => anyConjunct (fuel - 1) (b.instantiate1 x) f
  | _ => return false

/-- The heads a reading goes by: `r`'s head constant and the heads of what
it unfolds to, wrapper by wrapper, at most four. -/
def headChain (env : Environment) (r : Expr) : Array Name := Id.run do
  let mut out := #[]
  let mut e := r
  for _ in [0:4] do
    let .const c ls := e.getAppFn | break
    -- `Rfc.ofSteps` and the structure are how every reading is built, not
    -- which one it is.
    if c == `Machines.Rfc.ofSteps || c == `Machines.Rfc.mk then break
    out := out.push c
    let some (.defnInfo d) := env.find? c | break
    e := (d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs
    e := e.headBeta
  return out

/-- The reading `r` with its wrappers unfolded: each definition of a spec,
of `core/verification` or of a hand-written package whose value is another
application of a definition of the same type, until one whose value is the
`Rfc` itself (`Rfc.ofSteps`, a structure). -/
partial def readingOf (ctx : RfcAcceptance.Context) (r : Expr) (fuel : Nat := 4) : MetaM Expr := do
  if fuel == 0 then return r
  let .const c ls := r.getAppFn | return r
  let some (.defnInfo d) := (← getEnv).find? c | return r
  match ← constSource ctx c with
  | .leanCore | .library | .translation .. => return r
  | _ =>
    let v := ((d.value.instantiateLevelParams d.levelParams ls).beta r.getAppArgs).headBeta
    let .const c' _ := v.getAppFn | return r
    if c' == `Machines.Rfc.ofSteps || c' == `Machines.Rfc.mk then return r
    unless (← getEnv).find? c' matches some (.defnInfo _) do return r
    readingOf ctx v (fuel - 1)

/-- The theorems about the reading the report reads, from one pass over
the environment's hand-written theorems. -/
structure Scan where
  /-- Theorems concluding `r.Recoverable l t`, with the constants their
  proofs name. -/
  finishers : Array (Name × Array NameSet) := #[]
  /-- Of those, the ones for every `t`. -/
  always : Array Name := #[]
  /-- Theorems `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t`. -/
  witnesses : Array Name := #[]

/-- `∃ x, …` stripped of its existentials. -/
partial def stripExists (e : Expr) : Expr :=
  match e.getAppFnArgs with
  | (``Exists, #[_, .lam _ _ b _]) => stripExists b
  | _ => e

/-- Whether the `Rfc` argument of `e` (`Rfc.Recoverable` or `Rfc.Allowed`
applied) goes by one of `heads`. -/
def about (env : Environment) (heads : Array Name) (e : Expr) : Bool :=
  match e.getAppArgs[5]? with
  | some r => (headChain env r).any heads.contains
  | none => false

/-- The proof of a theorem concluding `r.Recoverable`, with what builds its
finishing extension: the definitions of the hand-written packages outside
the specs and `core/verification` it names (`reclaimTag`, `drainAll`), the
auxiliary lemmas Lean split it into, and the lemmas of those packages that
hand back an extension of the reading's own events (their statement names
`r.Own` or `r.Recoverable`, as `finish_one_live_record` does), transitively,
at most `limit` constants. -/
partial def finisherValues (ctx : RfcAcceptance.Context) (heads : Array Name) (value : Expr)
    (limit : Nat := 20000) : CoreM (Array Expr) := do
  let mut todo := value.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut out := #[value]
  let env ← getEnv
  while !todo.isEmpty do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c || seen.size ≥ limit then continue
    seen := seen.insert c
    match ← constSource ctx c with
    | .own | .other _ =>
      match env.find? c with
      | some (.defnInfo d) =>
        out := out.push d.value
        todo := d.value.getUsedConstants.toList ++ todo
      | some (.thmInfo t) =>
        let builds := (t.type.find? fun e =>
          (e.isAppOf `Machines.Rfc.Own || e.isAppOf `Machines.Rfc.Recoverable) &&
            about env heads e).isSome
        if c.isInternal || builds then
          out := out.push t.value
          todo := t.value.getUsedConstants.toList ++ todo
      | _ => pure ()
    | _ => pure ()
  return out

/-- The constructors an event term is built from, unfolding the
definitions of the hand-written packages at its head (`reclaimTag t` is
`{ pair := none, opens := none, ev := .entry (.reclaimed t) }`). -/
partial def ctorsIn (ctx : RfcAcceptance.Context) (fuel : Nat) (e : Expr) : CoreM NameSet := do
  if fuel == 0 then return {}
  let e := e.headBeta
  let .const c ls := e.getAppFn | return {}
  let env ← getEnv
  match env.find? c with
  | some (.ctorInfo _) =>
    let mut out : NameSet := ({} : NameSet).insert c
    for a in e.getAppArgs do
      out := (← ctorsIn ctx (fuel - 1) a).foldl (·.insert ·) out
    return out
  | some (.defnInfo d) =>
    match ← constSource ctx c with
    | .own | .other _ =>
      ctorsIn ctx (fuel - 1) ((d.value.instantiateLevelParams d.levelParams ls).beta e.getAppArgs)
    | _ => return {}
  | _ => return {}

/-- The events the expressions build, each as the constructors it is built
from: an element of a list of events (`[.host (.conn nm (reclaimTag t))]`),
or the body of a function that makes one (`replies.map fun r => .sendReply
…`). A case analysis names constructors in neither place. -/
partial def builtEvents (ctx : RfcAcceptance.Context) (ev : Name) (values : Array Expr) :
    CoreM (Array NameSet) := do
  let env ← getEnv
  let isEvent (e : Expr) : Bool := match e.getAppFn with
    | .const c _ => match env.find? c with
      | some (.ctorInfo k) => k.induct == ev
      | _ => false
    | _ => false
  let mut seen : Std.HashSet Expr := {}
  let mut out := #[]
  let mut stack := values.toList
  while !stack.isEmpty do
    let e :: rest := stack | break
    stack := rest
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .app f a =>
      if e.isAppOfArity ``List.cons 3 && (e.getArg! 0).getAppFn.constName? == some ev then
        out := out.push (← ctorsIn ctx 8 (e.getArg! 1))
      -- `have e := .deliverError r; …` then `e :: ext`.
      if f.isLambda && isEvent a then out := out.push (← ctorsIn ctx 8 a)
      -- `refine ⟨.completeReasm4 …, …⟩` for `∃ e, …`, then `e :: ext`.
      if e.isAppOfArity ``Exists.intro 4 && isEvent (e.getArg! 2) then
        out := out.push (← ctorsIn ctx 8 (e.getArg! 2))
      stack := f :: a :: stack
    | .lam _ t b _ =>
      if isEvent b then out := out.push (← ctorsIn ctx 8 b)
      stack := t :: b :: stack
    | .forallE _ t b _ => stack := t :: b :: stack
    | .letE _ t v b _ =>
      if isEvent v then out := out.push (← ctorsIn ctx 8 v)
      stack := t :: v :: b :: stack
    | .mdata _ b | .proj _ _ b => stack := b :: stack
    | _ => pure ()
  return out

/-- One pass over the theorems of the hand-written packages. -/
def scan (ctx : RfcAcceptance.Context) (heads : Array Name) (ev : Name) : MetaM Scan := do
  let env ← getEnv
  let mut out : Scan := {}
  let mut cands : Array (Name × TheoremVal) := #[]
  for (n, info) in env.constants.toList do
    let .thmInfo ti := info | continue
    -- Theorems of this file have no module; they are its own.
    if let some m := moduleOf env n then
      match ← moduleSource ctx m with
      | .leanCore | .library | .translation .. => continue
      | _ => pure ()
    let used := ti.type.getUsedConstants
    if used.contains `Machines.Rfc.Recoverable then cands := cands.push (n, ti)
  -- In name order, so the report reads the same on every run.
  for (n, ti) in cands.qsort (fun a b => toString a.1 < toString b.1) do
    let concl := ti.type.getForallBody
    if concl.isAppOf `Machines.Rfc.Recoverable && about env heads concl then
      let names ← builtEvents ctx ev (← finisherValues ctx heads ti.value)
      out := { out with finishers := out.finishers.push (n, names) }
      let every ← forallTelescope ti.type fun xs b => do
        let t := b.appArg!
        unless t.isFVar && xs.contains t do return false
        xs.allM fun x => do
          if x == t then return true
          return !(← inferType x).containsFVar t.fvarId!
      if every then out := { out with always := out.always.push n }
    if !ti.type.isForall then
      match (stripExists ti.type).getAppFnArgs with
      | (``And, #[a, b]) =>
        if a.isAppOf `Machines.Rfc.Allowed && b.isAppOf ``Not &&
            b.appArg!.isAppOf `Machines.Rfc.Recoverable && about env heads b.appArg! &&
            (← extraAxioms n).isEmpty then
          out := { out with witnesses := out.witnesses.push n }
      | _ => pure ()
  return out

/-- The checks on one path, read inside its binders: C5 on a discard, C7
on an event of this side alone. -/
def readPath (ctx : RfcAcceptance.Context) (step : Option Expr) (allowed : Expr)
    (finishers : Array (Name × Array NameSet)) (p : Path) (ev : Expr) (vars : Array Expr) :
    MetaM Path := do
  let env ← getEnv
  let mut p := p
  -- The step at this event: whether any log has it, whether it leaves the
  -- state as it was, and which arguments it pins by an equation.
  let read ← match step with
    | some st => stepAt st ev fun body s s' => do
        let same := (body.find? fun e => match e.eq? with
          | some (_, a, b) => (a == s' && b == s) || (a == s && b == s')
          | none => false).isSome
        let pinned ← vars.filterM fun v => anyConjunct 8 body fun e => match e.eq? with
          | some (_, a, b) => a == v || b == v
          | none => false
        let gone := (← guarded (refuted 16 body)).getD false
        return (body.getUsedConstants, same, gone, pinned)
    | none => pure none
  if let some (_, _, true, _) := read then return { p with ruledOut := true }
  if let some (_, same, _, _) := read then p := { p with unchanged := some same }
  let reachFrom := match read with
    | some (cs, _, _, _) => cs
    | none => allowed.getUsedConstants
  let pinned := match read with | some (_, _, _, ps) => ps | none => #[]
  -- Arguments the log picks freely: a function the step does not pin.
  for v in vars do
    if pinned.contains v then continue
    if ← functionTyped (← inferType v) then
      let name := (← v.fvarId!.getUserName).eraseMacroScopes
      let ty ← short (← inferType v) 80
      let line := s!"C7 free choice: {shortName p.ctors[0]!} has the argument {name} : {ty}, a function the log picks per event"
      p := { p with notes := p.notes.push line }
  if p.silent then
    let tagged := (tagsOf env .discard).filter fun t => (t.about.extract 1 t.about.size).any p.ctors.contains
    if tagged.isEmpty then
      let what := match p.unchanged with
        | some true => "; the step leaves the state as it was (a drop)"
        | some false => "; the step changes the state"
        | none => ""
      let took := if p.below == .some then "from below" else "from above"
      p := { p with notes := p.notes.push s!"C5 untagged discard: {p.show} takes an input {took} and gives nothing up or down{what}" }
    for t in tagged do
      let pred := t.about[0]!
      let mut why := #[]
      unless ← quoted pred do why := why.push s!"{pred}'s docstring has no `RFC text (verbatim):` quote"
      unless ← reaches ctx reachFrom pred do why := why.push s!"the step at {p.show} does not reach {pred}"
      if let some w ← badWitness t.decl (t.about) then why := why.push w
      p := { p with notes := p.notes.push <|
        if why.isEmpty then s!"C5 tagged: {p.show} by {t.decl} ({pred})"
        else s!"C5 tag fails: {p.show} by {t.decl}: {"; ".intercalate why.toList}" }
  if p.own then
    let tagged := ((tagsOf env .timer) ++ (tagsOf env .drain)).filter
      fun t => t.about.any p.ctors.contains
    -- A proof finishes a log with the event when it builds an event of
    -- every constructor of the path.
    let named := finishers.filter (fun f => f.2.any fun s => p.ctors.all s.contains) |>.map (·.1)
    let finishing := if named.isEmpty then ""
      else s!"; built in {named.size} proof{if named.size == 1 then "" else "s"} of `Recoverable`: {", ".intercalate ((named.toList.take 3).map toString)}{if named.size > 3 then ", …" else ""}"
    if tagged.isEmpty then
      let head := if named.isEmpty then "C7 untagged" else "C7 finishes logs, no trigger"
      p := { p with notes := p.notes.push s!"{head}: {p.show} takes nothing from either neighbour{finishing}" }
    for t in tagged do
      let kind := if t.kind == .timer then "timer" else "drain"
      p := { p with notes := p.notes.push <|
        match ← badWitness t.decl t.about with
        | none => s!"C7 tagged {kind}: {p.show} by {t.decl}"
        | some why => s!"C7 tag fails: {p.show} by {t.decl}: {why}" }
  return p

/-- A field of a configuration structure, or an argument of the reading,
and the value it is given. -/
structure Field where
  /-- Where it is: `ipChoices.timestampOption`. -/
  place : String
  /-- The structure's projection (none for an argument of the reading). -/
  proj : Option Name
  value : String
  /-- The value has no free variable: it is fixed, not the configuration's. -/
  fixed : Bool
  /-- The tag's verdict, or none for an untagged field. -/
  tag : Option String := none
  /-- A tagged field whose value breaks its tag. -/
  breaks : Bool := false
  /-- For a value built from binders: the literals written inside it. -/
  inner : Array String := #[]

/-- Whether values of type `t` are structures of the specs or of
`core/verification` (not of Lean's core or of a library or a translation),
after its arguments. -/
def configType (ctx : RfcAcceptance.Context) (t : Expr) : MetaM Bool :=
  forallTelescopeReducing t fun _ b => do
    let .const c _ := (← whnf b).getAppFn | return false
    unless isStructure (← getEnv) c do return false
    match ← constSource ctx c with
    | .leanCore | .library | .translation .. => return false
    | _ => return true

/-- The tag of a field and what its value makes of it. -/
def fieldTag (proj : Name) (value : Expr) (fixed : Bool) : MetaM (Option String × Bool) := do
  let env ← getEnv
  let ts := (tags env).filter fun t =>
    (t.decl == proj && (t.kind == .must || t.kind == .fromConfig)) ||
    (t.kind == .optional && t.about.contains proj)
  let some t := ts[0]? | return (none, false)
  match t.kind with
  | .must =>
    let some v := t.value | return (some "rfc_must", false)
    let same ← try isDefEq value v catch _ => pure false
    let shown ← short v 40
    return (some (if same then "rfc_must" else s!"rfc_must {shown}, given another value"), !same)
  | .fromConfig =>
    return (some (if fixed then "rfc_from_config, given a fixed value" else "rfc_from_config"), fixed)
  | _ =>
    let mut why := #[]
    unless ← quoted proj do why := why.push "no `RFC text (verbatim):` quote in its docstring"
    if let some w := (← badConsistency t.decl) then why := why.push w
    return (some (if why.isEmpty then s!"rfc_optional ({t.decl})" else s!"rfc_optional ({t.decl}): {"; ".intercalate why.toList}"),
      !why.isEmpty)
where
  badConsistency (w : Name) : MetaM (Option String) := do
    let some (.thmInfo _) := (← getEnv).find? w | return some s!"{w} is not a theorem"
    let extra ← extraAxioms w
    return if extra.isEmpty then none else some s!"{w} rests on {extra.toList}"

/-- The fields the value `v` (at `place`) fixes or takes from binders,
following structures and the definitions that build them. -/
partial def configFields (ctx : RfcAcceptance.Context) (place : String) (v : Expr) (fuel : Nat) :
    StateT (Array Field) MetaM Unit := do
  if fuel == 0 then return
  if ← notValue v then return
  -- A function building a structure (`cfgOf := tcpLocalConfigOf r`): its body.
  let v ← instantiateMVars v
  if v.isLambda then
    lambdaTelescope v fun _ b => configFields ctx place b (fuel - 1)
    return
  let w ← whnfCore v
  let env ← getEnv
  let .const c ls := w.getAppFn | return
  match env.find? c with
  | some (.ctorInfo kv) =>
    unless isStructure env kv.induct do return
    let names := getStructureFields env kv.induct
    for i in [0:names.size] do
      let some fv := w.getAppArgs[kv.numParams + i]? | continue
      let fname := names[i]!
      let proj := kv.induct ++ fname
      let here := s!"{place}.{fname}"
      if ← notValue fv then continue
      if ← configType ctx (← inferType fv) then
        configFields ctx here fv (fuel - 1)
      else
        let fw ← whnfCore fv
        let fixed := !fw.hasFVar
        let (tag, breaks) ← fieldTag proj fw fixed
        -- A function written in place (`getMaxSizes := fun … => (lengthLimit true 0, …)`):
        -- the values it fixes inside.
        let (_, lits) ← if fixed || !fw.isLambda then pure ((), #[]) else (literals fw).run #[]
        let value ← short fw 70
        modify (·.push { place := here, proj := some proj, value, fixed, tag, breaks, inner := lits })
  | some (.defnInfo d) =>
    match ← constSource ctx c with
    | .leanCore | .library | .translation .. => return
    | _ =>
      let body := ((d.value.instantiateLevelParams d.levelParams ls).beta w.getAppArgs).headBeta
      configFields ctx place body (fuel - 1)
  | _ => return

/-- The configuration the reading `rd` is applied to: each value argument,
followed into the structures it builds. -/
def readingFields (ctx : RfcAcceptance.Context) (rd : Expr) : MetaM (Array Field) := do
  let .const c _ := rd.getAppFn | return #[]
  let names ← forallTelescope (← inferType rd.getAppFn) fun ps _ => ps.mapM fun p => p.fvarId!.getUserName
  let mut out := #[]
  let args := rd.getAppArgs
  for i in [0:args.size] do
    let a := args[i]!
    if ← notValue a then continue
    let place := s!"{shortName c} {(names[i]?.getD `arg).eraseMacroScopes}"
    if ← configType ctx (← inferType a) then
      let (_, fs) ← (configFields ctx place a 6).run #[]
      out := out ++ fs
    else if (← whnf (← inferType a)).isForall then
      -- A function argument (`cfgOf`): the structures it builds.
      let (_, fs) ← (configFields ctx place a 6).run #[]
      out := out ++ fs
    else
      let fixed := !a.hasFVar
      out := out.push { place, proj := none, value := ← short a 70, fixed }
  return out

/-- C6 on the reading `r`: its `Due`, the witness and the theorems that it
is recoverable at every time. -/
def checkDue (r : Expr) (sc : Scan) : MetaM (Array String) := do
  let env ← getEnv
  let mut out := #[]
  let rw ← whnf r
  let fields := getStructureFields env `Machines.Rfc
  let some i := fields.findIdx? (· == `Due) | return #["C6: the reading's `Due` cannot be read"]
  let due ← if rw.isAppOf `Machines.Rfc.mk then pure (rw.getArg! (5 + i)) else mkAppM `Machines.Rfc.Due #[r]
  let tagged := (tagsOf env .noDeadline).filter fun t =>
    due.getAppFn.constName? == some t.decl ||
      (due.isLambda && (due.getUsedConstants.contains t.decl))
  if let some t := tagged[0]? then
    if ← quoted t.decl then
      out := out.push s!"C6: Due is {t.decl}, no deadline by the RFC (tagged rfc_no_deadline, quoted)"
    else
      out := out.push s!"C6 tag fails: Due is {t.decl}, tagged rfc_no_deadline, with no `RFC text (verbatim):` quote in its docstring"
  else if rw.isAppOf `Machines.Rfc.mk then
    let isFalse ← forallTelescopeReducing (← inferType due) fun ys _ => do
      return (← whnf (mkAppN due ys)).isConstOf ``False
    if isFalse then
      out := out.push "C6 no deadline: Due is the default `fun _ _ => False`, so `MeetsRfc.prepare`'s `¬ Due` asks nothing"
    else
      out := out.push s!"C6: Due is {← short due 100}"
  if sc.witnesses.isEmpty then
    out := out.push "C6 no witness: no theorem `∃ …, r.Allowed l ∧ ¬ r.Recoverable l t` for this reading, so no deadline is shown to bind"
  else
    out := out.push s!"C6 witness: {", ".intercalate (sc.witnesses.toList.map toString)}"
  for n in sc.always do
    out := out.push s!"C6 recoverable at every time: {n} states `Recoverable l t` with no hypothesis on t"
  return out

/-- The report on one reading `r` (an `Rfc`, in the binders of the
statement). -/
def reportRfc (ctx : RfcAcceptance.Context) (r : Expr) : MetaM (Array String) := do
  let env ← getEnv
  let rd ← readingOf ctx r
  let heads := (headChain env r ++ headChain env rd).foldl
    (fun acc h => if acc.contains h then acc else acc.push h) #[]
  let rty ← whnf (← inferType r)
  let some evType := rty.getAppArgs[0]? | return #["the reading's type is not `Rfc E B U W D`"]
  let evType ← whnf evType
  let .const i us := evType.getAppFn | return #[s!"the events {← short evType} are not an inductive type"]
  let some (.inductInfo iv) := env.find? i | return #[s!"the events {i} are not an inductive type"]
  -- Each section with a heartbeat budget of its own (`guarded`).
  let sc := (← guarded (scan ctx heads i)).getD {}
  let step := (← guarded (stepOf r)).getD none
  let allowed := (← guarded do whnf (← mkAppM `Machines.Rfc.Allowed #[r])).getD (mkConst ``True)
  let params := evType.getAppArgs.extract 0 iv.numParams
  let mut paths : Array Path := #[]
  let mut slow : Array Name := #[]
  for kn in iv.ctors do
    let kApp := mkAppN (mkConst kn us) params
    -- Each constructor with its own budget: one that takes too long is
    -- reported, not a failed build.
    let ps ← guarded <| do forallTelescopeReducing (← inferType kApp) fun xs _ => do
      let vars ← xs.filterM fun x => return !(← notValue x)
      explore r vars (mkAppN kApp xs) { ctors := #[kn] } 6
        (readPath ctx step allowed sc.finishers)
    match ps with
    | some ps => paths := paths ++ ps
    | none => slow := slow.push kn
  let ruled := (paths.filter (·.ruledOut)).size
  paths := paths.filter (!·.ruledOut)
  let mut out := #[s!"reading: {", ".intercalate (heads.toList.map toString)}; events {i} ({iv.ctors.length} constructors, {paths.size} paths, {ruled} more the step rules out){if step.isSome then "; steps by Rfc.ofSteps" else "; no step relation (the step labels are left out)"}"]
  let notes := (paths.flatMap (·.notes)).foldl
    (fun acc l => if acc.contains l then acc else acc.push l) #[]
  let unknown := paths.filter fun p => p.below == .unknown || p.above == .unknown || p.up == .unknown || p.down == .unknown
  for p in unknown do
    out := out.push s!"undetermined: {p.show}: a side could not be read after the splits"
  for k in slow do
    out := out.push s!"undetermined: {shortName k}: reading it ran past the heartbeat budget, so the report leaves it out"
  let count (pre : String) := (notes.filter (·.startsWith pre)).size
  out := out.push s!"C5 (tagged discards): {count "C5 untagged"} untagged, {count "C5 tagged"} tagged, {count "C5 tag fails"} failing tags"
  out := out ++ notes.filter (·.startsWith "C5")
  out := out.push "C6 (nonvacuous Due):"
  out := out ++ ((← guarded (checkDue r sc)).getD #["C6: the report ran past its heartbeat budget reading Due"])
  out := out.push s!"C7 (logs finished only by timer or drain events): {count "C7 finishes logs"} untagged events built by proofs of `Recoverable`, {count "C7 untagged"} other untagged, {count "C7 tagged"} tagged, {count "C7 tag fails"} failing tags, {count "C7 free choice"} free-choice arguments"
  out := out ++ notes.filter (·.startsWith "C7 finishes")
  out := out ++ notes.filter (·.startsWith "C7 untagged")
  out := out ++ notes.filter (·.startsWith "C7 tag")
  out := out ++ notes.filter (·.startsWith "C7 free")
  let fields := (← guarded (readingFields ctx rd)).getD #[]
  let fixed := fields.filter (·.fixed)
  let broken := fields.filter (·.breaks)
  out := out.push s!"B3 (configuration in the readings): {fixed.size} fixed values of {fields.size} fields and arguments, {broken.size} breaking their tags"
  for f in fixed do
    let tag := match f.tag with | some t => s!" [{t}]" | none => ""
    out := out.push s!"B3 fixed: {f.place} := {f.value}{tag}"
  for f in broken do
    unless f.fixed do
      out := out.push s!"B3 breaks its tag: {f.place} := {f.value} [{f.tag.getD ""}]"
  for f in fields do
    unless f.inner.isEmpty do
      let more := if f.inner.size > 3 then s!" and {f.inner.size - 3} more" else ""
      out := out.push s!"B3 literal inside a configured value: {f.place} has {", ".intercalate (f.inner.toList.take 3)}{more}"
  let tagged := fields.filter (·.tag.isSome)
  let untagged := fields.filter fun f => f.proj.isSome && f.tag.isNone
  out := out.push s!"E (configuration fields): {untagged.size} untagged, {tagged.size} tagged of {(fields.filter (·.proj.isSome)).size} fields"
  for f in untagged do
    out := out.push s!"E untagged: {f.place} ({if f.fixed then "fixed" else "from binders"})"
  return out

/-- Whether `c` is declared in a layer's `rfc-form` library, where the
readings of the RFC specs are written. -/
def inRfcForm (ctx : RfcAcceptance.Context) (c : Name) : MetaM Bool := do
  let some m := moduleOf (← getEnv) c | return false
  let some p ← place ctx m | return false
  return frameworkFolders.any fun f => f.endsWith "/rfc-form" && p.folder == ctx.root ++ "/" ++ f

/-- B3 on a `Reading` the form takes: every structure written in its
definition, or in the `rfc-form` definitions it names (two deep), with a
field given a closed value. These are what the reading hands the RFC spec
in place of what the record carries (`returnRoute := none`), or a record
read as a constant (IP's link failure with empty addresses). -/
def readingStructs (ctx : RfcAcceptance.Context) (rd : Expr) : MetaM (Array String) := do
  let env ← getEnv
  let .const c _ := rd.getAppFn | return #[]
  -- A reading written in place (`{ below := … }`, a notation at the theorem)
  -- is read as it is written.
  let inPlace := env.find? c matches some (.ctorInfo _)
  let mut defs : Array (Name × Expr) := #[]
  let mut todo : List (Name × Nat) :=
    if inPlace then rd.getUsedConstants.toList.map (·, 1) else [(c, 0)]
  if inPlace then defs := defs.push (`written_in_place, rd)
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let (n, depth) :: rest := todo | break
    todo := rest
    if seen.contains n || seen.size ≥ 400 then continue
    seen := seen.insert n
    let some (.defnInfo v) := env.find? n | continue
    unless n == c || (← inRfcForm ctx n) do continue
    defs := defs.push (n, v.value)
    if depth < 2 then
      todo := todo ++ v.value.getUsedConstants.toList.map (·, depth + 1)
  let mut out : Array String := #[]
  let mut visited : Std.HashSet Expr := {}
  for (n, v) in defs do
    let mut stack := [v]
    while !stack.isEmpty do
      let e :: rest := stack | break
      stack := rest
      if visited.contains e then continue
      visited := visited.insert e
      match e with
      | .app f a => stack := f :: a :: stack
      | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
      | .letE _ t v b _ => stack := t :: v :: b :: stack
      | .mdata _ b | .proj _ _ b => stack := b :: stack
      | _ => pure ()
      let .const k _ := e.getAppFn | continue
      let some (.ctorInfo kv) := env.find? k | continue
      unless isStructure env kv.induct && e.getAppNumArgs == kv.numParams + kv.numFields do continue
      -- The reading itself is code, not a value it fixes.
      if kv.induct == `Machines.Reading then continue
      match ← constSource ctx kv.induct with
      | .leanCore | .library | .translation .. => continue
      | _ => pure ()
      let names := getStructureFields env kv.induct
      for i in [0:names.size] do
        let some a := e.getAppArgs[kv.numParams + i]? | continue
        if a.hasLooseBVars || a.hasFVar || a.hasMVar then continue
        if a.isConstOf ``Unit.unit || a.isConstOf ``PUnit.unit then continue
        if ← notValue a then continue
        let proj := kv.induct ++ names[i]!
        let (tag, _) ← fieldTag proj a true
        let tagText := match tag with | some t => s!" [{t}]" | none => ""
        let line := s!"B3 fixed in the reading: {proj} := {← short a 60} (in {n}){tagText}"
        unless out.contains line do out := out.push line
  return out

/-- `unfoldLocal`, except a definition whose value is an `Rfc` or a `Reading` (a reading
written in the theorem's own package, as the Discard example's): the
report reads it by its name, as the theorems about it do. -/
def unfoldLocalKeepingReadings (ctx : RfcAcceptance.Context) (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  let e ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c ls =>
      match (← getEnv).find? c with
      | some (.defnInfo d) =>
        let reading ← forallTelescope d.type fun _ b => do
          let b ← whnf b
          return b.isAppOf `Machines.Rfc || b.isAppOf `Machines.Reading
        if reading then return .continue
        match ← constSource ctx c with
        | .own | .other _ =>
          return .visit ((d.value.instantiateLevelParams d.levelParams ls).beta x.getAppArgs)
        | _ => return .continue
      | _ => return .continue
    | _ => return .continue)
  Core.betaReduce (← zetaReduce e)

/-- The report on one reading, never a failure: past its heartbeat budget or
on an error it says so in one line. -/
def guardedReport (ctx : RfcAcceptance.Context) (r : Expr) : MetaM (Array String) := do
  match ← guarded (reportRfc ctx r) with
  | some lines => return lines
  | none => return #["the report on this reading stopped: it ran past its heartbeat budget or failed"]

syntax (name := stackShapeReport) "#stack_shape_report " ident : command

@[command_elab stackShapeReport] def elabStackShapeReport : CommandElab := fun stx => do
  let `(#stack_shape_report $id) := stx | throwUnsupportedSyntax
  let ctx ← context
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some info := (← getEnv).find? c | throwError "unknown constant {c}"
  let lines ← liftTermElabM do
    let type ← unfoldLocalKeepingReadings ctx info.type
    forallTelescope type fun xs body => do
      -- A definition whose value is an `Rfc`: read it for any arguments.
      if (← whnf body).isAppOf `Machines.Rfc then
        return #[s!"Rfc {c}:"] ++
          (← guardedReport ctx (mkAppN (mkConst c (info.levelParams.map Level.param)) xs))
      -- A top theorem: each `Rfc` its form takes.
      let (``Exists, #[_, .lam n t b bi]) := body.getAppFnArgs
        | return #["no form `∃ Rel, Rel s₀ [] [] ∧ F …` in the statement, and it is not an Rfc"]
      withLocalDecl n bi t fun rel => do
        let (``And, #[_, form]) := (b.instantiate1 rel).getAppFnArgs
          | return #["no form `∃ Rel, Rel s₀ [] [] ∧ F …` in the statement"]
        let mut out := #[]
        for a in form.getAppArgs do
          -- Each argument, and each part of its report, with a heartbeat
          -- budget of its own (`guarded`).
          let ty := (← guarded do whnfR (← inferType a)).getD (mkConst ``True)
          if ty.isAppOf `Machines.Rfc then
            out := out.push ((← guarded do return s!"Rfc {← short a 120}:").getD "Rfc:")
            out := out ++ (← guardedReport ctx a)
          if ty.isAppOf `Machines.Reading then
            let lines := (← guarded (readingStructs ctx a)).getD
              #["the report ran past its heartbeat budget reading this Reading"]
            let head := (← guarded do return s!"Reading {← short a 120}").getD "Reading"
            out := out.push s!"{head}: B3 (structures the reading writes): {lines.size} fixed fields"
            out := out ++ lines
        return out
  logInfo m!"#stack_shape_report {c} (report only: nothing here fails a build)\n{"\n".intercalate lines.toList}"

end ShapeReport
